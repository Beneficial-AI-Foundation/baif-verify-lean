module

prelude
public import Init.Data.List.Basic
public import Init.Data.List.Impl
public import Init.Data.UInt.Basic
public import Init.Data.ByteArray.Basic
public import CODE.Checker.Api
public import CODE.Checker.Json

@[expose] public section

namespace Checker

namespace Rpc

/-! ## The request body (chain.py:154-190; spec section 1.1) -/

/-- The lower-case hexadecimal digit (ASCII) of a value below 16 (as `Checker.hexDigit`). -/
def hexDigit (n : UInt8) : UInt8 :=
  if n < 10 then 48 + n else 87 + n

/-- Two lower-case hexadecimal digits per byte of `bs`, high half first, after `acc` reversed (a
loop; `hexBytes bs` is `Checker.hexEncode bs`). -/
def hexBytesLoop : List UInt8 → List UInt8 → List UInt8
  | acc, [] => acc.reverse
  | acc, x :: xs => hexBytesLoop (hexDigit (x % 16) :: hexDigit (x / 16) :: acc) xs

/-- Two lower-case hexadecimal digits per byte (`"0x" + tx_hash.hex()`, chain.py:186). -/
def hexBytes (bs : List UInt8) : List UInt8 := hexBytesLoop [] bs

/-- The digit of `n % 16`, as `Nat.digitChar` writes it. -/
def hexDigitNat (n : Nat) : UInt8 := hexDigit (UInt8.ofNat (n % 16))

/-- `Nat.toDigitsCore 16` on bytes: the digits of `n` in base 16 before `ds`, most significant
first, with `fuel` bounding the number of digits. -/
def hexNatLoop : Nat → Nat → List UInt8 → List UInt8
  | 0, _, ds => ds
  | fuel + 1, n, ds =>
    let d := hexDigitNat n
    if n / 16 = 0 then d :: ds else hexNatLoop fuel (n / 16) (d :: ds)

/-- Lower-case hexadecimal without leading zeros, `0` for 0: the digits of Python's `hex(n)`
(`Spec.hexNat`, `Nat.toDigits 16`). -/
def hexNat (n : Nat) : List UInt8 := hexNatLoop (n + 1) n []

/-- `"jsonrpc":"2.0","id":1,"method":"` -/
def envHead : List UInt8 :=
  [34, 106, 115, 111, 110, 114, 112, 99, 34, 58, 34, 50, 46, 48, 34, 44, 34, 105, 100, 34, 58, 49, 44,
    34, 109, 101, 116, 104, 111, 100, 34, 58, 34]

/-- `","params":` -/
def envMid : List UInt8 := [34, 44, 34, 112, 97, 114, 97, 109, 115, 34, 58]

/-- The body httpx sends: `{"jsonrpc":"2.0","id":1,"method":M,"params":P}`, compact, keys in
this order (transport.py:110, `json=` with httpx's compact encoding; spec section 1.1, seen on
the wire in m0's out_05). -/
def envelope (method params : List UInt8) : List UInt8 :=
  [123] ++ envHead ++ method ++ envMid ++ params ++ [125]

/-- `eth_chainId` -/
def mChainId : List UInt8 := [101, 116, 104, 95, 99, 104, 97, 105, 110, 73, 100]

/-- `eth_getBlockByNumber` -/
def mBlock : List UInt8 :=
  [101, 116, 104, 95, 103, 101, 116, 66, 108, 111, 99, 107, 66, 121, 78, 117, 109, 98, 101, 114]

/-- `eth_getTransactionReceipt` -/
def mReceipt : List UInt8 :=
  [101, 116, 104, 95, 103, 101, 116, 84, 114, 97, 110, 115, 97, 99, 116, 105, 111, 110, 82, 101, 99,
    101, 105, 112, 116]

/-- `eth_getTransactionCount` -/
def mNonce : List UInt8 :=
  [101, 116, 104, 95, 103, 101, 116, 84, 114, 97, 110, 115, 97, 99, 116, 105, 111, 110, 67, 111, 117,
    110, 116]

/-- `"finalized"`, quotes included. -/
def finalizedTag : List UInt8 := [34, 102, 105, 110, 97, 108, 105, 122, 101, 100, 34]

/-- `false` or `true`. -/
def boolText (b : Bool) : List UInt8 := if b then [116, 114, 117, 101] else [102, 97, 108, 115, 101]

/-- A block tag as `_tag` sends it (chain.py:154-155): `"finalized"`, or `hex(n)` in quotes. -/
def tagText : BlockTag → List UInt8
  | .finalized => finalizedTag
  | .num n => [34, 48, 120] ++ hexNat n ++ [34]

end Rpc

open Rpc

/-- The body that httpx sends for a question (spec section 1.1):
`{"jsonrpc":"2.0","id":1,"method":"<method>","params":<params>}`, compact, keys in this order
(`Spec.body`; X10). The nonce question sends the evidence's sender text verbatim (checks.py:129;
chain.py:190; . -/
def requestBody (q : Question) : List UInt8 :=
  match q with
  | .chainId => envelope mChainId [91, 93]
  | .block t full => envelope mBlock ([91] ++ tagText t ++ [44] ++ boolText full ++ [93])
  | .receipt h => envelope mReceipt ([91, 34, 48, 120] ++ hexBytes h ++ [34, 93])
  | .nonce s => envelope mNonce ([91, 34] ++ s ++ [34, 44] ++ finalizedTag ++ [93])

namespace Rpc

/-! ## The reply (transport.py:42-52, 101-124; chain.py:166-172) -/

/-- ASCII lower case of a byte (`Spec.lowerB`). -/
def lowerB (b : UInt8) : UInt8 := if 0x41 ≤ b ∧ b ≤ 0x5A then b + 32 else b

/-- The ASCII characters that Python's `str.strip()` removes: 0x09-0x0D, 0x1C-0x20
(`Spec.isPyBlank`). -/
def isPyBlank (b : UInt8) : Bool := (0x09 ≤ b && b ≤ 0x0D) || (0x1C ≤ b && b ≤ 0x20)

/-- `strip()` restricted to ASCII blanks (`Spec.stripB`). -/
def stripB (v : List UInt8) : List UInt8 := ((v.dropWhile isPyBlank).reverse.dropWhile isPyBlank).reverse

/-- The values `vs`, each after `, `, after `acc` (all reversed): a loop. -/
def joinLoop : List UInt8 → List (List UInt8) → List UInt8
  | acc, [] => acc.reverse
  | acc, v :: vs => joinLoop (List.reverseAux v (32 :: 44 :: acc)) vs

/-- Repeated headers joined with `, `, as httpx joins them (`Spec.joinValues`). -/
def joinValues : List (List UInt8) → List UInt8
  | [] => []
  | v :: vs => joinLoop v.reverse vs

/-- `content-encoding` -/
def contentEncoding : List UInt8 := [99, 111, 110, 116, 101, 110, 116, 45, 101, 110, 99, 111, 100, 105, 110, 103]

/-- `identity` -/
def identity : List UInt8 := [105, 100, 101, 110, 116, 105, 116, 121]

/-- `_read_capped`'s test (transport.py:45; `Spec.EncodingOk`): no `Content-Encoding`, or one whose
joined value, stripped and lower-cased, is empty or `identity`. Header names are compared in ASCII
lower case, as httpx compares them. Only ASCII blanks are stripped and only ASCII letters
lowered: a value that needs Python's other blanks is refused, a listed difference (DIS-22). -/
def encodingOk (hs : List (List UInt8 × List UInt8)) : Bool :=
  let vals := (hs.filter (fun h => h.1.map lowerB == contentEncoding)).map Prod.snd
  let v := (stripB (joinValues vals)).map lowerB
  vals.isEmpty || v.isEmpty || v == identity

/-- `error` -/
def errorKey : List UInt8 := [101, 114, 114, 111, 114]

/-- `result` -/
def resultKey : List UInt8 := [114, 101, 115, 117, 108, 116]

/-- Only containers have keys to check. Skip scalars without copying their values. -/
def enqueue (ds : List JsonDoc) (d : JsonDoc) : List JsonDoc :=
  if d.isArray || d.isObject then d :: ds else ds

/-- Use decoded code points so escapes cannot hide a repeated key. -/
def addMember (acc : List (List Nat) × List JsonDoc) (k v : JsonDoc) :
    Option (List (List Nat) × List JsonDoc) :=
  match k.str? with
  | none => none
  | some cs =>
    if acc.1.contains cs then none
    else some (cs :: acc.1, enqueue acc.2 v)

/-- Check one object and queue its children, or queue the children of an array. -/
def children (d : JsonDoc) (ds : List JsonDoc) : Option (List JsonDoc) :=
  if d.isObject then (d.foldMembers addMember ([], ds)).map Prod.snd
  else if d.isArray then d.foldItems (fun s v => some (enqueue s v)) ds
  else some ds

/-- One step per container. Each has its own opening byte. -/
def uniqueKeys : Nat → List JsonDoc → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, d :: ds =>
    match children d ds with
    | none => false
    | some more => uniqueKeys n more

def idKey : List UInt8 := [105, 100]
def versionKey : List UInt8 := [106, 115, 111, 110, 114, 112, 99]

/-- Every request uses integer 1 and JSON-RPC 2.0. -/
def labelled (d : JsonDoc) : Bool :=
  (d.field idKey).any (fun x => x.isNumber && x.stop - x.start == 1 && x.numText? == some [49]) &&
    (d.field versionKey).any (fun x => x.strEq [50,46,48])

/-- A non-null error wins. Otherwise take the result, including null. -/
def payloadAnswer (d : JsonDoc) : Answer :=
  if d.isObject then
    let res : Answer := match d.field resultKey with
      | some r => .result r
      | none => .unreachable
    match d.field errorKey with
    | some e => if e.isNull then res else .rpcError
    | none => res
  else .unreachable

def envelopeAnswer (d : JsonDoc) : Answer :=
  if labelled d && uniqueKeys d.text.size [d] then payloadAnswer d else .unreachable

end Rpc

/-- What `JsonRpc.call` and `Provider._call` make of one HTTP reply, in transport.py's order: a
failure, a status other than 200, a refused `Content-Encoding` (stripped and lower-cased, repeated
headers joined with `, `, not empty or `identity`), a body over `answerCap`, a body that is not a
JSON text the Lean reads (the strict subset of `json.loads` on bytes, `Spec.Text .answer`: UTF-8,
where a leading byte order mark is skipped and surrogates, escaped or encoded in UTF-8, are taken,
as `json.loads` takes them (transport.py:114); no `NaN` or `Infinity`, no UTF-16 or UTF-32, no
integer of more than 4300 digits, nesting within `jsonDepth .answer`), or an envelope that is not
an object with a `result` or a non-null `error`: `unreachable`. A non-null `error` (it wins over
`result`): `rpcError`. Else the slice of `result`. Both require the request id, version and unique keys throughout. -/
def httpAnswer (r : HttpReply) : Answer :=
  match r with
  | .failed => .unreachable
  | .reply status hs body =>
    if status = 200 then
      if encodingOk hs then
        if body.size ≤ answerCap then
          match scanJson .answer body with
          | some d => envelopeAnswer d
          | none => .unreachable
        else .unreachable
      else .unreachable
    else .unreachable

/-- What the core does with the `--rpc` value when the first question is due (independent.py:147,
176; transport.py:101-116):
  - `ask`: within httpx's length limits the value is a URL of the narrow form the Lean asks at (`Spec.RpcAsk`), and httpx asks
    the same host, port and target: every question becomes an `Action.ask`;
  - `unreachable`: within those limits httpx raises `UnsupportedProtocol` before any connection (no or another scheme,
    no host: `Spec.RpcUnreachable`), so the Python answers `unavailable`, `provider_unreachable`,
    exit 2. The Lean mirrors it: the first question is answered `unreachable` by the core itself,
    and nothing is asked;
  - `refuse`: every other value: `Refusal.rpcUrl` at the first question. Where httpx raises
    (`InvalidURL`, a port above 65535) this is a library accident ; for the values the
    Python asks at or answers `unreachable` for, it is the Lean's own limit. -/
inductive RpcClass where
  | ask
  | unreachable
  | refuse
  deriving DecidableEq

namespace Rpc

/-- An ASCII digit. -/
def isDigit (b : UInt8) : Bool := 0x30 ≤ b && b ≤ 0x39

/-- The value of decimal digits. -/
def digitsVal (ds : List UInt8) : Nat := ds.foldl (fun n b => 10 * n + (b.toNat - 0x30)) 0

/-- A hexadecimal digit of either case. -/
def hexVal (b : UInt8) : Option Nat :=
  if 0x30 ≤ b ∧ b ≤ 0x39 then some (b.toNat - 0x30)
  else if 0x61 ≤ b ∧ b ≤ 0x66 then some (b.toNat - 0x61 + 10)
  else if 0x41 ≤ b ∧ b ≤ 0x46 then some (b.toNat - 0x41 + 10)
  else none

/-- An ASCII letter. -/
def isAlphaB (b : UInt8) : Bool := (0x41 ≤ b && b ≤ 0x5A) || (0x61 ≤ b && b ≤ 0x7A)

/-- An ASCII upper-case letter. -/
def isUpperB (b : UInt8) : Bool := 0x41 ≤ b && b ≤ 0x5A

/-- A hexadecimal digit of either case. -/
def isHexB (b : UInt8) : Bool := (hexVal b).isSome

/-- `-._~!$&()*+,;=:@/?` -/
def pathPunct : List UInt8 := [45, 46, 95, 126, 33, 36, 38, 40, 41, 42, 43, 44, 59, 61, 58, 64, 47, 63]

/-- A character a path or query may hold in the Lean's ask class. -/
def isPathChar (b : UInt8) : Bool :=
  isAlphaB b || isDigit b || pathPunct.contains b

/-- A path and query of the ask class. -/
def pathOk : List UInt8 → Bool
  | [] => true
  | 0x25 :: a :: c :: rest => isHexB a && isHexB c && pathOk rest
  | c :: rest => isPathChar c && pathOk rest

/-- The parts of `h` between the separator `sep`, after the part `cur` (reversed) and the parts
`acc` (reversed): a loop. -/
def splitLoop (sep : UInt8) : List UInt8 → List UInt8 → List (List UInt8) → List (List UInt8)
  | [], cur, acc => (cur.reverse :: acc).reverse
  | b :: rest, cur, acc =>
    if b = sep then splitLoop sep rest [] (cur.reverse :: acc) else splitLoop sep rest (b :: cur) acc

/-- The parts of a text between the separator `sep` (`Spec.splitOn`). -/
def splitOn (sep : UInt8) (h : List UInt8) : List (List UInt8) := splitLoop sep h [] []

/-- The parts of a text between dots. -/
def dotParts (h : List UInt8) : List (List UInt8) := splitOn 0x2E h

/-- The segments of a path between slashes. -/
def slashParts (h : List UInt8) : List (List UInt8) := splitOn 0x2F h

/-- A host of the ask class. -/
def hostOk (h : List UInt8) : Bool :=
  h != [] && h.all (fun b => isAlphaB b || isDigit b || b = 0x2E || b = 0x2D || b = 0x5F) &&
    (let ps := dotParts h
     if ps.length = 4 && ps.all (fun p => 1 ≤ p.length && p.length ≤ 3 && p.all isDigit) then
       ps.all (fun p => p = [0x30] || (p.head? != some 0x30 && digitsVal p ≤ 255))
     else true)

/-- A port of the ask class: 1 to 5 digits, 1-65535. -/
def portOk (p : List UInt8) : Bool :=
  1 ≤ p.length && p.length ≤ 5 && p.all isDigit && 1 ≤ digitsVal p && digitsVal p ≤ 65535

/-- An authority of the ask class: a host, then optionally `:` and a port. -/
def authOk (a : List UInt8) : Bool :=
  match a.span (· != 0x3A) with
  | (h, []) => hostOk h
  | (h, _ :: p) => hostOk h && portOk p

/-- A character of an RFC 3986 scheme after its first letter. -/
def isSchemeChar (b : UInt8) : Bool := isAlphaB b || isDigit b || b = 0x2B || b = 0x2D || b = 0x2E

/-- A URL's scheme and the text after its `:`, when it starts with one. -/
def splitScheme (u : List UInt8) : Option (List UInt8 × List UInt8) :=
  match u.span isSchemeChar with
  | (s, 0x3A :: rest) =>
    match s with
    | c :: _ => if isAlphaB c then some (s, rest) else none
    | [] => none
  | _ => none

/-- `http` -/
def httpText : List UInt8 := [104, 116, 116, 112]

/-- `https` -/
def httpsText : List UInt8 := [104, 116, 116, 112, 115]

/-- `http` or `https`, in any letter case. -/
def isHttpScheme (s : List UInt8) : Bool :=
  s.map lowerB == httpText || s.map lowerB == httpsText

/-- `ws` or `wss`, in any letter case. -/
def isWsScheme (s : List UInt8) : Bool :=
  s.map lowerB == [119, 115] || s.map lowerB == [119, 115, 115]

/-- The authority and the path-and-query after `//`. -/
def splitAuthority (rest : List UInt8) : List UInt8 × List UInt8 :=
  rest.span (fun b => b != 0x2F && b != 0x3F)

/-- `http` or `https`, in lower case only, for the ask class. -/
def isAskScheme (s : List UInt8) : Bool := s == httpText || s == httpsText

/-- The longest prefix of `xs` whose bytes satisfy `p`, after `acc` reversed: a loop
(`List.takeWhile`). -/
def takeWhileLoop (p : UInt8 → Bool) : List UInt8 → List UInt8 → List UInt8
  | acc, [] => acc.reverse
  | acc, x :: xs => if p x then takeWhileLoop p (x :: acc) xs else acc.reverse

/-- A path (before any `?`) with no segment `.` or `..`. -/
def noDotSegment (p : List UInt8) : Bool :=
  let path := takeWhileLoop (· != 0x3F) [] p
  (slashParts path).all (fun g => g != [0x2E] && g != [0x2E, 0x2E])

/-- An authority as the ask class writes it. -/
def askAuthOk (dflt : Nat) (a : List UInt8) : Bool :=
  match a.span (· != 0x3A) with
  | (h, []) => hostOk h && !h.any isUpperB
  | (h, _ :: p) => hostOk h && !h.any isUpperB && portOk p && p.head? != some 0x30 && digitsVal p != dflt

/-- **The ask class** (`Spec.RpcAsk`). -/
def rpcAsk (u : List UInt8) : Bool :=
  match splitScheme u with
  | some (s, 0x2F :: 0x2F :: rest) =>
    isAskScheme s && (askAuthOk (if s == httpsText then 443 else 80) (splitAuthority rest).1 &&
      pathOk (splitAuthority rest).2 && noDotSegment (splitAuthority rest).2)
  | _ => false

/-- **The unreachable class** (`Spec.RpcUnreachable`). -/
def rpcUnreachable (u : List UInt8) : Bool :=
  u.isEmpty ||
  (match splitScheme u with
   | some (s, 0x2F :: 0x2F :: rest) =>
     let a := (splitAuthority rest).1
     let p := (splitAuthority rest).2
     if isHttpScheme s then a.isEmpty && pathOk p
     else !isWsScheme s && (a.isEmpty || authOk a) && pathOk p
   | some (s, rest) => !isWsScheme s && pathOk rest
   | none => !u.contains 0x3A && !(u.take 2 == [0x2F, 0x2F]) && pathOk u)

end Rpc

/-- At the first question, refuse URLs that httpx 0.28.1 rejects as too long.
It permits 65,536 characters. Both non-refusal classes are ASCII only, so we can
count bytes. For an unschemed relative path the client prepends a slash before
checking the component limit. A leading slash is already counted and a query
leaves at most 65,535 path characters. See httpx/_urlparse.py (MAX_URL_LENGTH)
and _client.py (_merge_url). Within these bounds use the three syntax classes
of Spec.rpcClassOf -/
def rpcClass (url : List UInt8) : RpcClass :=
  let n := url.length
  if n > 65536 || (n == 65536 && url.head? != some 0x2F &&
      !url.contains 0x3A && !url.contains 0x3F) then .refuse
  else if Rpc.rpcAsk url then .ask else if Rpc.rpcUnreachable url then .unreachable else .refuse

end Checker
