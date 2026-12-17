module

prelude
public import Init.Data.ByteArray.Basic
public import CODE.Checker.Api

@[expose] public section

namespace Checker

/-- Where a JSON text comes from: a provider's answer, read from bytes (transport.py:114), or a
file the command opens in text mode (the evidence, independent.py:164; the signers file, :174). -/
inductive JsonSource where
  | answer
  | file
  deriving DecidableEq

def jsonDepth : JsonSource → Nat
  | .answer => 9994
  | .file => 9998

namespace Json

/-! ## Bytes -/

/-- The byte at `i` of the slice of `b` that ends before `stop`, or 0 outside it (at or after
`stop`, or past the end of `b`). No JSON text holds a 0 byte, so no reader takes a 0 for a byte
it expects. -/
def byteAt (b : ByteArray) (stop i : Nat) : UInt8 :=
  if i < stop then
    if h : i < b.size then b.get i h else 0
  else 0

/-- JSON's blanks: space, tab, line feed, carriage return (RFC 8259; `json.loads`'s
`[ \t\n\r]*`). -/
def isWs (c : UInt8) : Bool := c == 32 || c == 9 || c == 10 || c == 13

/-- An ASCII decimal digit. -/
def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

/-- A UTF-8 continuation byte, 0x80 to 0xBF. -/
def isCont (c : UInt8) : Bool := 128 ≤ c && c ≤ 191

/-- The value of a hexadecimal digit of either case (as `Spec.hexVal`). -/
def hexDigitVal (c : UInt8) : Option Nat :=
  if 48 ≤ c ∧ c ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c ∧ c ≤ 102 then some (c.toNat - 87)
  else if 65 ≤ c ∧ c ≤ 70 then some (c.toNat - 55)
  else none

/-- The value of the four hexadecimal digits at `i` of a `\u` escape, either case. -/
def hex4 (b : ByteArray) (stop i : Nat) : Option Nat :=
  match hexDigitVal (byteAt b stop i), hexDigitVal (byteAt b stop (i + 1)),
      hexDigitVal (byteAt b stop (i + 2)), hexDigitVal (byteAt b stop (i + 3)) with
  | some d₁, some d₂, some d₃, some d₄ => some (((d₁ * 16 + d₂) * 16 + d₃) * 16 + d₄)
  | _, _, _, _ => none

/-- Skip blanks from `i`: the position of the first byte that is not one (`stop` at the end of
the slice). -/
def skipWs (b : ByteArray) (stop : Nat) : (fuel : Nat) → (i : Nat) → Nat
  | 0, i => i
  | fuel + 1, i => if isWs (byteAt b stop i) then skipWs b stop fuel (i + 1) else i

/-! ## Strings -/

/-- One step through the body of a string literal:
  - `close next`: the closing quote; `next` is the position after it;
  - `char c next`: one character, the code point `c`, and the position after it;
  - `bad`: the bytes at this position are not a character of a string `json.loads` accepts
    (a raw control character, an unknown escape, a short `\u`, bad UTF-8, the end of the
    slice before the closing quote). -/
inductive Chr where
  | close (next : Nat)
  | char (c : Nat) (next : Nat)
  | bad

/-- The character of a one-letter escape after `\` (`"`, `\`, `/`, `b`, `f`, `n`, `r`, `t`). -/
def escapeChar (e : UInt8) : Option Nat :=
  if e = 34 then some 34
  else if e = 92 then some 92
  else if e = 47 then some 47
  else if e = 98 then some 8
  else if e = 102 then some 12
  else if e = 110 then some 10
  else if e = 114 then some 13
  else if e = 116 then some 9
  else none

/-- The character that the UTF-8 sequence at `i` (lead byte `c`, at least 0x80) stands for, as
Python's decoder reads it: shortest forms only, code points up to 0x10FFFF. A surrogate
(`ED A0..BF xx`) is taken when `strict` is false ('surrogatepass': an answer's bytes,
transport.py:114) and refused when it is true (a text-mode file, independent.py:164, :174). -/
def utf8At (b : ByteArray) (strict : Bool) (stop i : Nat) (c : UInt8) : Chr :=
  let c₁ := byteAt b stop (i + 1)
  let c₂ := byteAt b stop (i + 2)
  let c₃ := byteAt b stop (i + 3)
  if 194 ≤ c ∧ c ≤ 223 then
    if isCont c₁ then .char ((c.toNat - 192) * 64 + (c₁.toNat - 128)) (i + 2) else .bad
  else if 224 ≤ c ∧ c ≤ 239 then
    let lo : UInt8 := if c = 224 then 160 else 128
    let hi : UInt8 := if c = 237 ∧ strict = true then 159 else 191
    if lo ≤ c₁ ∧ c₁ ≤ hi ∧ isCont c₂ then
      .char ((c.toNat - 224) * 4096 + (c₁.toNat - 128) * 64 + (c₂.toNat - 128)) (i + 3)
    else .bad
  else if 240 ≤ c ∧ c ≤ 244 then
    let lo : UInt8 := if c = 240 then 144 else 128
    let hi : UInt8 := if c = 244 then 143 else 191
    if lo ≤ c₁ ∧ c₁ ≤ hi ∧ isCont c₂ ∧ isCont c₃ then
      .char ((c.toNat - 240) * 262144 + (c₁.toNat - 128) * 4096 + (c₂.toNat - 128) * 64 +
        (c₃.toNat - 128)) (i + 4)
    else .bad
  else .bad

/-- One character of a string's body at `i` (`Spec.Piece`). A `\u` escape of a high surrogate
followed at once by a `\u` escape of a low surrogate is one character, the pair joined, as
Python joins them (`Spec.Piece.pair`; `_json.c`, scanstring); any other `\u` escape is its own
code point, a lone surrogate included. A surrogate written in UTF-8 is never joined. -/
def strStep (b : ByteArray) (strict : Bool) (stop i : Nat) : Chr :=
  if i < stop then
    let c := byteAt b stop i
    if c = 34 then .close (i + 1)
    else if c = 92 then
      let e := byteAt b stop (i + 1)
      if e = 117 then
        match hex4 b stop (i + 2) with
        | none => .bad
        | some v =>
          if 55296 ≤ v ∧ v < 56320 ∧ byteAt b stop (i + 6) = 92 ∧ byteAt b stop (i + 7) = 117 then
            match hex4 b stop (i + 8) with
            | some w =>
              if 56320 ≤ w ∧ w < 57344 then .char (65536 + (v - 55296) * 1024 + (w - 56320)) (i + 12)
              else .char v (i + 6)
            | none => .char v (i + 6)
          else .char v (i + 6)
      else
        match escapeChar e with
        | some x => .char x (i + 2)
        | none => .bad
    else if c < 32 then .bad
    else if c < 128 then .char c.toNat (i + 1)
    else utf8At b strict stop i c
  else .bad

/-- The position after the closing quote of the string whose body starts at `i`, or `none` if the
string is not one `json.loads` accepts. -/
def strEnd (b : ByteArray) (strict : Bool) (stop : Nat) : (fuel : Nat) → (i : Nat) → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    match strStep b strict stop i with
    | .close j => some j
    | .char _ j => strEnd b strict stop fuel j
    | .bad => none

/-- The fold of `f` over the code points of the string whose body starts at `i`, stopping at the
first `none`; `none` also if the string is not well formed. -/
def strFold {σ : Type} (b : ByteArray) (stop : Nat) (f : σ → Nat → Option σ) :
    (fuel : Nat) → (i : Nat) → σ → Option σ
  | 0, _, _ => none
  | fuel + 1, i, s =>
    match strStep b false stop i with
    | .close _ => some s
    | .char c j =>
      match f s c with
      | some s' => strFold b stop f fuel j s'
      | none => none
    | .bad => none

/-! ## Numbers and literals -/

/-- Decimal digits from `i`: the position after them, and their count added to `n`. -/
def digitsEnd (b : ByteArray) (stop : Nat) : (fuel : Nat) → (i n : Nat) → Nat × Nat
  | 0, i, n => (i, n)
  | fuel + 1, i, n =>
    if isDigit (byteAt b stop i) then digitsEnd b stop fuel (i + 1) (n + 1) else (i, n)

/-- The longest integer, in digits, that Python's `int()` reads (its integer string limit,
4300; the sign is not counted). -/
def maxIntDigits : Nat := 4300

/-- **The number rule** (`Spec.NumOk`) -/
def numberAccepted (intDigits : Nat) (frac expo : Bool) : Bool :=
  frac || expo || decide (intDigits ≤ maxIntDigits)

/-- The end of the number that starts at `i`: `-? (0 | [1-9][0-9]*) (. [0-9]+)? ([eE] [+-]?
[0-9]+)?`, the longest such text, and accepted by `numberAccepted`; else `none`. -/
def numEnd (b : ByteArray) (stop i : Nat) : Option Nat :=
  let j := if byteAt b stop i = 45 then i + 1 else i
  let c := byteAt b stop j
  let int : Option (Nat × Nat) :=
    if c = 48 then some (j + 1, 1)
    else if 49 ≤ c ∧ c ≤ 57 then some (digitsEnd b stop (stop + 1) j 0)
    else none
  match int with
  | none => none
  | some (k, n) =>
    let fr : Option (Nat × Bool) :=
      if byteAt b stop k = 46 then
        match digitsEnd b stop (stop + 1) (k + 1) 0 with
        | (k₂, m) => if m = 0 then none else some (k₂, true)
      else some (k, false)
    match fr with
    | none => none
    | some (k₂, frac) =>
      let e := byteAt b stop k₂
      let ex : Option (Nat × Bool) :=
        if e = 101 ∨ e = 69 then
          let s := byteAt b stop (k₂ + 1)
          let k₃ := if s = 43 ∨ s = 45 then k₂ + 2 else k₂ + 1
          match digitsEnd b stop (stop + 1) k₃ 0 with
          | (k₄, m) => if m = 0 then none else some (k₄, true)
        else some (k₂, false)
      match ex with
      | none => none
      | some (k₄, expo) => if numberAccepted n frac expo then some k₄ else none

/-- The end of `true`, `false` or `null` at `i`, or `none`. -/
def literalEnd (b : ByteArray) (stop i : Nat) : Option Nat :=
  let c := byteAt b stop i
  if c = 116 ∧ byteAt b stop (i + 1) = 114 ∧ byteAt b stop (i + 2) = 117 ∧
      byteAt b stop (i + 3) = 101 then some (i + 4)
  else if c = 102 ∧ byteAt b stop (i + 1) = 97 ∧ byteAt b stop (i + 2) = 108 ∧
      byteAt b stop (i + 3) = 115 ∧ byteAt b stop (i + 4) = 101 then some (i + 5)
  else if c = 110 ∧ byteAt b stop (i + 1) = 117 ∧ byteAt b stop (i + 2) = 108 ∧
      byteAt b stop (i + 3) = 108 then some (i + 4)
  else none

/-- The end of the string, number or literal that starts at `i` with the byte `c`. -/
def scalarEnd (b : ByteArray) (strict : Bool) (stop i : Nat) (c : UInt8) : Option Nat :=
  if c = 34 then strEnd b strict stop (stop + 1) (i + 1)
  else if c = 45 ∨ isDigit c then numEnd b stop i
  else literalEnd b stop i

/-! ## The scan -/

/-- What the automaton expects next:
  - `value closeOk`: a value (after `:`, after `,` in an array, at the top); `closeOk` just after
    `[`, where `]` may come instead;
  - `key closeOk`: a key (after `,` in an object); `closeOk` just after `{`, where `}` may come
    instead;
  - `colon`: the `:` after a key;
  - `after`: a value has ended; with no container open, the scan is done. -/
inductive Mode where
  | value (closeOk : Bool)
  | key (closeOk : Bool)
  | colon
  | after

/-- The end of the one JSON value that starts at `i` (blanks before it skipped), with `depth`
containers open, listed in `stack` (innermost first, `true` an object): the position just after
it, or `none` if the bytes from `i` are not a value of `json.loads`'s grammar within the slice,
with at most `limit` containers open at once. Strings are checked with `strict` (see `utf8At`).
Every step consumes at least one byte or ends, so `stop + 1 - i` steps of fuel are enough. -/
def valueEnd (b : ByteArray) (strict : Bool) (limit stop : Nat) :
    (fuel : Nat) → (i depth : Nat) → (stack : List Bool) → (m : Mode) → Option Nat
  | 0, _, _, _, _ => none
  | fuel + 1, i, depth, stack, m =>
    match m, stack with
    | .after, [] => some i
    | _, _ =>
      if i < stop then
        let c := byteAt b stop i
        if isWs c then valueEnd b strict limit stop fuel (i + 1) depth stack m
        else
          match m with
          | .value closeOk =>
            if c = 123 then
              if depth < limit then
                valueEnd b strict limit stop fuel (i + 1) (depth + 1) (true :: stack) (.key true)
              else none
            else if c = 91 then
              if depth < limit then
                valueEnd b strict limit stop fuel (i + 1) (depth + 1) (false :: stack) (.value true)
              else none
            else if c = 93 then
              match closeOk, stack with
              | true, false :: rest => valueEnd b strict limit stop fuel (i + 1) (depth - 1) rest .after
              | _, _ => none
            else
              match scalarEnd b strict stop i c with
              | some j => valueEnd b strict limit stop fuel j depth stack .after
              | none => none
          | .key closeOk =>
            if c = 34 then
              match strEnd b strict stop (stop + 1) (i + 1) with
              | some j => valueEnd b strict limit stop fuel j depth stack .colon
              | none => none
            else if c = 125 then
              match closeOk, stack with
              | true, true :: rest => valueEnd b strict limit stop fuel (i + 1) (depth - 1) rest .after
              | _, _ => none
            else none
          | .colon =>
            if c = 58 then valueEnd b strict limit stop fuel (i + 1) depth stack (.value false)
            else none
          | .after =>
            match stack with
            | true :: rest =>
              if c = 44 then valueEnd b strict limit stop fuel (i + 1) depth stack (.key false)
              else if c = 125 then valueEnd b strict limit stop fuel (i + 1) (depth - 1) rest .after
              else none
            | false :: rest =>
              if c = 44 then valueEnd b strict limit stop fuel (i + 1) depth stack (.value false)
              else if c = 93 then valueEnd b strict limit stop fuel (i + 1) (depth - 1) rest .after
              else none
            | [] => some i
      else none

/-- The end of the value that starts exactly at `i` inside a slice that ends before `stop`, as
the extraction skips it: no depth limit beyond the slice's own length (a text that `scanJson`
accepted is within its limit everywhere), strings read as an answer's ('surrogatepass': every
string a file's strict reading accepts is accepted here and decodes the same). -/
def skipValue (b : ByteArray) (stop i : Nat) : Option Nat :=
  valueEnd b false stop stop (stop + 1) i 0 [] (.value false)

/-- Where an answer's text starts: after a UTF-8 byte order mark, if there is one (`json.loads`
on bytes decodes with 'utf-8-sig' then, transport.py:114). -/
def bomEnd (b : ByteArray) : Nat :=
  if byteAt b b.size 0 = 239 ∧ byteAt b b.size 1 = 187 ∧ byteAt b b.size 2 = 191 then 3 else 0

/-- The members of an object, from the key whose opening quote is at `i`: the fold of `f` over
each key's slice (quotes included) and its value's slice, in order, stopping at the first
`none`. -/
def membersFold {σ : Type} (b : ByteArray) (stop : Nat) (f : σ → JsonDoc → JsonDoc → Option σ) :
    (fuel : Nat) → (i : Nat) → σ → Option σ
  | 0, _, _ => none
  | fuel + 1, i, s =>
    if byteAt b stop i = 34 then
      match strEnd b false stop (stop + 1) (i + 1) with
      | none => none
      | some ke =>
        let c := skipWs b stop (stop + 1) ke
        if byteAt b stop c = 58 then
          let v := skipWs b stop (stop + 1) (c + 1)
          match skipValue b stop v with
          | none => none
          | some ve =>
            match f s ⟨b, i, ke⟩ ⟨b, v, ve⟩ with
            | none => none
            | some s' =>
              let n := skipWs b stop (stop + 1) ve
              let x := byteAt b stop n
              if x = 44 then membersFold b stop f fuel (skipWs b stop (stop + 1) (n + 1)) s'
              else if x = 125 then some s'
              else none
        else none
    else none

/-- The elements of an array, from the element that starts at `i`: the fold of `f` over each
element's slice, in order, stopping at the first `none`. -/
def itemsFold {σ : Type} (b : ByteArray) (stop : Nat) (f : σ → JsonDoc → Option σ) :
    (fuel : Nat) → (i : Nat) → σ → Option σ
  | 0, _, _ => none
  | fuel + 1, i, s =>
    match skipValue b stop i with
    | none => none
    | some e =>
      match f s ⟨b, i, e⟩ with
      | none => none
      | some s' =>
        let n := skipWs b stop (stop + 1) e
        let x := byteAt b stop n
        if x = 44 then itemsFold b stop f fuel (skipWs b stop (stop + 1) (n + 1)) s'
        else if x = 93 then some s'
        else none

/-- The bytes from `i` to the end of the slice (at most `fuel` of them), after `acc` reversed. -/
def bytesLoop (b : ByteArray) (stop : Nat) : (fuel : Nat) → (i : Nat) → List UInt8 → List UInt8
  | 0, _, acc => acc.reverse
  | fuel + 1, i, acc =>
    if i < stop then
      if h : i < b.size then bytesLoop b stop fuel (i + 1) (b.get i h :: acc) else acc.reverse
    else acc.reverse

end Json

open Json

/-- The whole of `b` as one JSON value with optional blanks around it: the slice of the value
itself (no byte order mark, no blanks; `text` is `b`), or `none` if `b` is not a JSON text of the
strict subset for its source (`Spec.Text src`). -/
def scanJson (src : JsonSource) (b : ByteArray) : Option JsonDoc :=
  let strict : Bool := match src with
    | .answer => false
    | .file => true
  let p : Nat := match src with
    | .answer => bomEnd b
    | .file => 0
  let s := skipWs b b.size (b.size + 1) p
  match valueEnd b strict (jsonDepth src) b.size (b.size + 1) s 0 [] (.value false) with
  | some e => if skipWs b b.size (b.size + 1) e = b.size then some ⟨b, s, e⟩ else none
  | none => none

/-! ## Reading a slice

Every function below reads a slice that holds one JSON value of a text `scanJson` accepted, or
one that these functions made from such a slice. On such a slice the kind tests look at its
first byte, and the folds do not fail for want of a well-formed text (only when `f` says
`none`). -/

/-- The first byte of the slice (0 if it is empty). -/
def JsonDoc.byte0 (d : JsonDoc) : UInt8 := byteAt d.text d.stop d.start

/-- The value is `null`. -/
def JsonDoc.isNull (d : JsonDoc) : Bool := d.byte0 == 110

/-- The value is a string. -/
def JsonDoc.isString (d : JsonDoc) : Bool := d.byte0 == 34

/-- The value is an array. -/
def JsonDoc.isArray (d : JsonDoc) : Bool := d.byte0 == 91

/-- The value is an object. -/
def JsonDoc.isObject (d : JsonDoc) : Bool := d.byte0 == 123

/-- The value is a number. -/
def JsonDoc.isNumber (d : JsonDoc) : Bool := d.byte0 == 45 || isDigit d.byte0

/-- The value of `true` or `false`; `none` for any other value. -/
def JsonDoc.bool? (d : JsonDoc) : Option Bool :=
  if d.byte0 == 116 then some true else if d.byte0 == 102 then some false else none

/-- The bytes of the slice, as a list. Only for short values: a number whose text a rule reads,
or a value printed back. -/
def JsonDoc.toBytes (d : JsonDoc) : List UInt8 := bytesLoop d.text d.stop (d.stop - d.start) d.start []

/-- The text of a number (`Spec.Json.num` keeps the text); `none` for any other value. -/
def JsonDoc.numText? (d : JsonDoc) : Option (List UInt8) :=
  if d.isNumber then some d.toBytes else none

/-- The fold of `f` over the code points of a string, in order (escapes decoded, a `\u` pair
joined), stopping at the first `none`; `none` if the value is not a string. Reads the string in
place: a long one is never copied. -/
def JsonDoc.foldStr {σ : Type} (d : JsonDoc) (f : σ → Nat → Option σ) (init : σ) : Option σ :=
  if d.byte0 == 34 then strFold d.text d.stop f (d.stop + 1) (d.start + 1) init else none

/-- The code points of a string (`Spec.Json.str`); `none` if the value is not a string. Only for
short strings: a long one is checked with `foldStr`. -/
def JsonDoc.str? (d : JsonDoc) : Option (List Nat) :=
  (d.foldStr (fun acc c => some (c :: acc)) []).map List.reverse

/-- The value is the string whose code points are the bytes of `s`, one each (ASCII keys and
constants), compared in place. -/
def JsonDoc.strEq (d : JsonDoc) (s : List UInt8) : Bool :=
  match d.foldStr (fun rest c => match rest with
      | k :: ks => if k.toNat = c then some ks else none
      | [] => none) s with
  | some [] => true
  | _ => false

/-- The fold of `f` over the members of an object, in order and with repeated keys kept: the
key's slice (the string literal, quotes included) and the value's slice. Stops at the first
`none`; `none` if the value is not an object. -/
def JsonDoc.foldMembers {σ : Type} (d : JsonDoc) (f : σ → JsonDoc → JsonDoc → Option σ) (init : σ) :
    Option σ :=
  if d.byte0 == 123 then
    let i := skipWs d.text d.stop (d.stop + 1) (d.start + 1)
    if byteAt d.text d.stop i == 125 then some init
    else membersFold d.text d.stop f (d.stop + 1) i init
  else none

/-- The members of an object, in order and with repeated keys kept (key slice, value slice);
`none` if the value is not an object. -/
def JsonDoc.members (d : JsonDoc) : Option (List (JsonDoc × JsonDoc)) :=
  (d.foldMembers (fun acc k v => some ((k, v) :: acc)) []).map List.reverse

/-- The value of the member whose key is the string `key` (its bytes taken as code points, one
each), the last one when the key is repeated, as a Python dict keeps it (`Spec.Json.field`);
`none` if there is none or the value is not an object. -/
def JsonDoc.field (d : JsonDoc) (key : List UInt8) : Option JsonDoc :=
  match d.foldMembers (fun found k v => some (if k.strEq key then some v else found)) none with
  | some r => r
  | none => none

/-- The fold of `f` over the elements of an array, in order, stopping at the first `none`;
`none` if the value is not an array. Check each element here when the array can be long. -/
def JsonDoc.foldItems {σ : Type} (d : JsonDoc) (f : σ → JsonDoc → Option σ) (init : σ) : Option σ :=
  if d.byte0 == 91 then
    let i := skipWs d.text d.stop (d.stop + 1) (d.start + 1)
    if byteAt d.text d.stop i == 93 then some init
    else itemsFold d.text d.stop f (d.stop + 1) i init
  else none

/-- `g` of every element of an array, in order, or `none` at the first element where `g` gives
`none` (no later element is read) or if the value is not an array (`Spec.optAll (xs.map g)`). -/
def JsonDoc.mapItems {α : Type} (d : JsonDoc) (g : JsonDoc → Option α) : Option (List α) :=
  (d.foldItems (fun acc x => (g x).map (fun y => y :: acc)) []).map List.reverse

/-- The slices of the elements of an array; `none` if the value is not an array. Keeps one slice
per element: for a long array use `mapItems` or `foldItems`, which check while they read. -/
def JsonDoc.items (d : JsonDoc) : Option (List JsonDoc) := d.mapItems some

end Checker
