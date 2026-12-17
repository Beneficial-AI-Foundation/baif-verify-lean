module

prelude
public import Init.Data.List.Basic
public import Init.Data.UInt.Basic
public import Init.Data.ByteArray.Basic
public import CODE.Checker.Api

@[expose] public section

namespace Checker.CurlArgs

/-! ## The configuration on curl's standard input -/

/-- `bytes` with a backslash before every `"` (34) and every `\` (92), put after `acc` (held in
reverse order). The recursive call is the last thing a step does, so the compiled code is a
loop. -/
def escapeLoop : List UInt8 → List UInt8 → List UInt8
  | [], acc => acc.reverse
  | c :: cs, acc =>
    if c = 34 ∨ c = 92 then escapeLoop cs (c :: 92 :: acc) else escapeLoop cs (c :: acc)

/-- The bytes, escaped for a double-quoted value of curl's config syntax. -/
def escape (bytes : List UInt8) : List UInt8 := escapeLoop bytes []

/-- The text the shell writes to curl's standard input for one question: `url = "<url>"`, a line
feed, `data-binary = "<body>"`, a line feed, each value escaped. -/
def config (url body : List UInt8) : List UInt8 :=
  [117, 114, 108, 32, 61, 32, 34] ++ escape url ++ [34, 10] ++  -- `url = "`, `"` and a line feed
    [100, 97, 116, 97, 45, 98, 105, 110, 97, 114, 121, 32, 61, 32, 34] ++  -- `data-binary = "`
    escape body ++ [34, 10]

/-- Whether one question can be written as curl's configuration at all: the URL
has no control character, no blank, no DEL, no `"` and no `\`, and the body no NUL, line feed or
carriage return (curl reads its configuration line by line: such a byte would end the value and
start a line of the asker's choosing) and does not start with `@` (curl would send the file of
that name instead). The core asks only at URLs of a narrow form
(`Rpc.rpcClass`) and its bodies are JSON with every control character escaped, so this refuses
nothing the core asks; the shell checks it again before curl runs. -/
def carriable (url body : List UInt8) : Bool :=
  url.all (fun c => 32 < c && c != 127 && c != 34 && c != 92) &&
    body.all (fun c => c != 0 && c != 10 && c != 13) && body.head? != some 64

/-- The most bytes of curl's output that the shell reads: the cap of one answer and 65,536 bytes
for the status lines and headers. -/
def readLimit : Nat := answerCap + 65536

/-! ## curl's output with `-i` -/

/-- The index of the first line feed (10) at or after `i`, or `none` if there is none before the
end (`fuel` bounds the steps: the bytes left). -/
def lineEnd (b : ByteArray) : (fuel i : Nat) → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    if h : i < b.size then
      if b.get i h = 10 then some i else lineEnd b fuel (i + 1)
    else none

/-- The bytes `b[i]` to `b[i + n - 1]`, in order, in front of `acc`. -/
def sliceLoop (b : ByteArray) (i : Nat) : (n : Nat) → List UInt8 → List UInt8
  | 0, acc => acc
  | n + 1, acc =>
    if h : i + n < b.size then sliceLoop b i n (b.get (i + n) h :: acc) else sliceLoop b i n acc

/-- The line that starts at `i` and ends before the line feed at `e`, without a carriage return
(13) just before that line feed. -/
def lineAt (b : ByteArray) (i e : Nat) : List UInt8 :=
  match (sliceLoop b i (e - i) []).reverse with
  | 13 :: rest => rest.reverse
  | rest => rest.reverse

/-- Whether a byte is a blank or a tab (h11's optional white space). -/
def isBlank (c : UInt8) : Bool := c == 32 || c == 9

/-- The bytes without the blanks and tabs at their start. -/
def dropBlanks : List UInt8 → List UInt8
  | [] => []
  | c :: cs => if isBlank c then dropBlanks cs else c :: cs

/-- The bytes without the blanks and tabs at both ends. -/
def trimBlanks (bytes : List UInt8) : List UInt8 :=
  (dropBlanks (dropBlanks bytes).reverse).reverse

/-- Whether a byte may stand in an HTTP token (RFC 9110 section 5.6.2: a letter, a digit, or one
of ``!#$%&'*+-.^_`|~``). -/
def isTokenByte (c : UInt8) : Bool :=
  (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) ||
    c == 33 || c == 35 || c == 36 || c == 37 || c == 38 || c == 39 || c == 42 || c == 43 ||
    c == 45 || c == 46 || c == 94 || c == 95 || c == 96 || c == 124 || c == 126

/-- Whether a byte may stand in a header value once the blanks and tabs around it are cut: any
byte but NUL, a line feed, a vertical tab, a form feed and a carriage return (h11's `field-value`:
`field-vchar` is any byte but NUL and white space, and only blanks and tabs stand between). -/
def isValueByte (c : UInt8) : Bool := c != 0 && c != 10 && c != 11 && c != 12 && c != 13

/-- A header line cut at its first colon: the name (the bytes before it) and the rest, after
`acc` (the name so far, in reverse order). `none` if there is no colon. -/
def splitColon : List UInt8 → List UInt8 → Option (List UInt8 × List UInt8)
  | [], _ => none
  | c :: cs, acc => if c = 58 then some (acc.reverse, cs) else splitColon cs (c :: acc)

/-- A header line as h11 reads it: a non-empty token, a colon, and the value without the blanks
and tabs around it; `none` for any other line. -/
def headerOf (line : List UInt8) : Option (List UInt8 × List UInt8) :=
  match splitColon line [] with
  | none => none
  | some (name, rest) =>
    let value := trimBlanks rest
    if name ≠ [] ∧ name.all isTokenByte ∧ value.all isValueByte then some (name, value) else none

/-- Whether a byte is an ASCII digit. -/
def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

/-- Lower case for ASCII field names and transfer codings. -/
def lower (b : UInt8) : UInt8 := if 65 ≤ b ∧ b ≤ 90 then b + 32 else b

def lengthField : List UInt8 :=
  [99, 111, 110, 116, 101, 110, 116, 45, 108, 101, 110, 103, 116, 104]  -- content-length

def transferField : List UInt8 :=
  [116, 114, 97, 110, 115, 102, 101, 114, 45, 101, 110, 99, 111, 100, 105, 110, 103]  -- transfer-encoding

def chunked : List UInt8 := [99, 104, 117, 110, 107, 101, 100]

/-- h11._headers.normalize_and_validate requires the same decimal text for
every length, even across comma lists. Keep the text to compare leading zeros. -/
def lengthPart (prev : Option (List UInt8)) (rev : List UInt8) : Option (List UInt8) :=
  let digits := trimBlanks rev.reverse
  if digits = [] ∨ digits.length > 20 ∨ !digits.all isDigit then none
  else if prev = none ∨ prev = some digits then some digits else none

def lengths (prev : Option (List UInt8)) : List UInt8 → List UInt8 → Option (List UInt8)
  | [], rev => lengthPart prev rev
  | c :: cs, rev =>
    if c = 44 then
      match lengthPart prev rev with
      | none => none
      | some n => lengths (some n) cs []
    else lengths prev cs (c :: rev)

/-- Reject conflicting or invalid framing fields even when curl returned success.
The only transfer coding h11 supports is a single chunked field. -/
def framingOk : List (List UInt8 × List UInt8) → Option (List UInt8) → Bool → Bool
  | [], _, _ => true
  | (name, value) :: rest, prev, seen =>
    let key := name.map lower
    if key = lengthField then
      match lengths prev value [] with
      | none => false
      | some n => framingOk rest (some n) seen
    else if key = transferField then
      if seen ∨ value.map lower ≠ chunked then false else framingOk rest prev true
    else framingOk rest prev seen

/-- httpcore caps an *incomplete* header event at 100 KiB. The actual
acceptance of larger events depends on read boundaries. Apply this limit
to the complete status and header prefix, including informational blocks. -/
def headerLimit : Nat := 102400

/-- The bytes after the first blank (32), or `none`. -/
def afterBlank : List UInt8 → Option (List UInt8)
  | [] => none
  | c :: cs => if c = 32 then some cs else afterBlank cs

/-- The status of a status line: it starts with `HTTP/`, and after its first blank come three
digits, then a blank or the end of the line. -/
def statusOf (line : List UInt8) : Option Nat :=
  match line with
  | 72 :: 84 :: 84 :: 80 :: 47 :: rest =>  -- `HTTP/`
    match afterBlank rest with
    | some (d1 :: d2 :: d3 :: tail) =>
      if isDigit d1 ∧ isDigit d2 ∧ isDigit d3 ∧ (tail = [] ∨ tail.head? = some 32) then
        some ((d1.toNat - 48) * 100 + (d2.toNat - 48) * 10 + (d3.toNat - 48))
      else none
    | _ => none
  | _ => none

/-- The headers so far (`acc`, in reverse order) with the pending header line `p` read, if there
is one; `none` if it is no header. -/
def withPending (acc : List (List UInt8 × List UInt8)) :
    Option (List UInt8) → Option (List (List UInt8 × List UInt8))
  | none => some acc
  | some p =>
    match headerOf p with
    | some hd => some (hd :: acc)
    | none => none

/-- The header lines of one block, from the line that starts at `i` up to the empty line: the
headers in order and the index just after the empty line, or `none` (a line that is no header,
or the end of the output before the empty line). `acc` holds the headers read so far in reverse
order, `pending` the last line, not read yet: a line that starts with a blank or a tab continues
it (obsolete line folding, which h11 reads: the line without its leading blanks and tabs is put
after the pending one with one blank between); such a line with nothing pending is no header. -/
def headersFrom (b : ByteArray) : (fuel i : Nat) → Option (List UInt8) →
    List (List UInt8 × List UInt8) → Option (List (List UInt8 × List UInt8) × Nat)
  | 0, _, _, _ => none
  | fuel + 1, i, pending, acc =>
    match lineEnd b (headerLimit - i) i with
    | none => none
    | some e =>
      match lineAt b i e with
      | [] =>
        match withPending acc pending with
        | some hs => some (hs.reverse, e + 1)
        | none => none
      | c :: rest =>
        if isBlank c then
          match pending with
          | none => none
          | some p => headersFrom b fuel (e + 1) (some (p ++ 32 :: dropBlanks rest)) acc
        else
          match withPending acc pending with
          | some hs => headersFrom b fuel (e + 1) (some (c :: rest)) hs
          | none => none

/-- The reply in curl's output from the block that starts at `i`: blocks with a 1xx status except 101 are
passed over, the first other block is the reply, its body is the rest of the output. `fuel`
bounds the blocks (each one takes at least one byte). -/
def replyFrom (b : ByteArray) : (fuel i : Nat) → HttpReply
  | 0, _ => .failed
  | fuel + 1, i =>
    match lineEnd b (headerLimit - i) i with
    | none => .failed
    | some e =>
      match statusOf (lineAt b i e) with
      | none => .failed
      | some status =>
        match headersFrom b (b.size - e) (e + 1) none [] with
        | none => .failed
        | some (headers, next) =>
          if status < 100 ∨ status = 101 ∨ !framingOk headers none false then .failed
          else if status < 200 then replyFrom b fuel next
          else .reply status headers (b.extract next b.size)

/-- The reply for curl's exit code and its standard output with `-i`: `failed` unless curl
exited with 0 and its output holds a reply as `replyFrom` reads it. -/
def replyOf (exit : Nat) (out : ByteArray) : HttpReply :=
  if exit = 0 then replyFrom out (out.size + 1) 0 else .failed

/-- The shell asks curl to append a newline and the number of body bytes it
downloaded. Find this suffix from the end, with room for at most eight digits
(the cap is 33554432). No body byte is interpreted as part of the count. -/
def bodySize (b : ByteArray) : (fuel stop mul total : Nat) → Option (Nat × Nat)
  | 0, _, _, _ => none
  | fuel + 1, stop, mul, total =>
    if h : 0 < stop ∧ stop ≤ b.size then
      let c := b.get (stop - 1) (Nat.lt_of_lt_of_le (Nat.sub_lt h.1 (Nat.zero_lt_succ 0)) h.2)
      if c = 10 ∧ mul > 1 then some (stop - 1, total)
      else if isDigit c then bodySize b fuel (stop - 1) (10 * mul) (total + mul * (c.toNat - 48))
      else none
    else none

/-- curl -i includes the trailer fields of chunked responses after the
body. Check the fields as headers, then omit them from the JSON, like httpx.
Recorded replay events have no size suffix and use replyOf directly. -/
def liveReply (exit : Nat) (out : ByteArray) : HttpReply :=
  if exit ≠ 0 then .failed else
    match bodySize out 9 out.size 1 0 with
    | none => .failed
    | some (stop, size) =>
      if stop > readLimit ∨ size > answerCap then .failed else
        match replyOf exit (out.extract 0 stop) with
        | .failed => .failed
        | .reply status hs b =>
          if size = b.size then .reply status hs b
          else if b.size < size ∨ b.size - size > headerLimit ∨
              !hs.any (fun h => h.1.map lower == transferField) then .failed
          else
            let tail := (b.extract size b.size).push 10
            match headersFrom tail tail.size 0 none [] with
            | none => .failed
            | some (fields, next) =>
              if next = tail.size ∧ framingOk fields none false then
                .reply status hs (b.extract 0 size)
              else .failed

end Checker.CurlArgs
