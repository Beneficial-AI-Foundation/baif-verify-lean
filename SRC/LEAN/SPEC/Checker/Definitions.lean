/-
Definitions shared by the claims and their proofs. Import the command itself
so that the specifications refer to the same functions that the program uses.
-/
module

public import CODE.Checker.Run
public import SPEC.Checker.OptionErrors

@[expose] public section

namespace Checker.ChainRequirements

open Checker Checker.Chain

/-! # Independent restatements of the Python -/

namespace Spec

/-! ## Text -/

/-- The bytes of an ASCII text. -/
def bytesOf (s : String) : List UInt8 := s.toList.map (fun c => c.toNat.toUInt8)

/-- The code points of a text. -/
def codesOf (s : String) : List Nat := s.toList.map Char.toNat

/-- The bytes of a slice: `text[start]` to `text[stop - 1]`. -/
def slice (d : JsonDoc) : List UInt8 := (d.text.toList.drop d.start).take (d.stop - d.start)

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

/-- `bytes.fromhex` on digits only (no blanks): `none` for an odd count or a non-digit. -/
def hexBytes : List UInt8 → Option (List UInt8)
  | [] => some []
  | [_] => none
  | a :: b :: rest =>
    match hexVal a, hexVal b, hexBytes rest with
    | some x, some y, some r => some ((16 * x + y).toUInt8 :: r)
    | _, _, _ => none

/-- `int()` of a decimal text that protocol.py's pattern `^(0|[1-9][0-9]*)$` accepted: Python
refuses more than 4300 digits (its integer string limit; spec section 4b, `independent.py:97`,
`:99`). -/
def pyInt (t : List UInt8) : Option Nat := if t.length ≤ 4300 then some (digitsVal t) else none

/-- The decimal text of a number (Python's `str(int)`). -/
def decText (n : Nat) : List UInt8 := (Nat.toDigits 10 n).map (fun c => c.toNat.toUInt8)

/-- Lower-case hexadecimal without leading zeros, `0` for 0 (the digits of Python's `hex()`). -/
def hexNat (n : Nat) : List UInt8 := (Nat.toDigits 16 n).map (fun c => c.toNat.toUInt8)

/-- A JSON value as `json.loads` gives it. Strings are lists of code points; numbers keep their
text. An object keeps every member in order; lookup takes the last of duplicate keys, as a
Python dict does. -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (text : List UInt8)
  | str (cs : List Nat)
  | arr (xs : List Json)
  | obj (kvs : List (List Nat × Json))

/-- `doc.get(key)` on a dict; `none` for a missing key or a value that is not an object. -/
def Json.field : Json → List Nat → Option Json
  | .obj kvs, k => (kvs.reverse.find? (fun kv => kv.1 == k)).map Prod.snd
  | _, _ => none

/-- JSON's blanks: space, tab, line feed, carriage return. -/
def isWs (b : UInt8) : Bool := b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D

/-- Blanks only. -/
def Ws (w : List UInt8) : Prop := ∀ b ∈ w, isWs b = true

/-- The integer part of a number: `0`, or a digit 1-9 and digits. -/
def IntDigits (i : List UInt8) : Prop :=
  i = [0x30] ∨ ∃ d ds, i = d :: ds ∧ 0x31 ≤ d ∧ d ≤ 0x39 ∧ ∀ x ∈ ds, isDigit x = true

/-- At least one digit, digits only. -/
def SomeDigits (ds : List UInt8) : Prop := ds ≠ [] ∧ ∀ x ∈ ds, isDigit x = true

/-- `t` is a JSON number with the integer part `i`, the fraction digits `f` (`[]`: no fraction)
and the exponent `x` (`none`: no exponent). -/
def NumText (t i f : List UInt8) (x : Option Int) : Prop :=
  ∃ s fpart epart, t = s ++ i ++ fpart ++ epart ∧ (s = [] ∨ s = [0x2D]) ∧ IntDigits i ∧
    (fpart = [] ∧ f = [] ∨ fpart = 0x2E :: f ∧ SomeDigits f) ∧
    (epart = [] ∧ x = none ∨
      ∃ e sg ds, epart = e :: sg ++ ds ∧ (e = 0x65 ∨ e = 0x45) ∧ SomeDigits ds ∧
        (sg = [] ∧ x = some (digitsVal ds) ∨ sg = [0x2B] ∧ x = some (digitsVal ds) ∨
          sg = [0x2D] ∧ x = some (-(digitsVal ds : Int))))

def floatBound : Nat := 2 ^ 1024 - 2 ^ 970

/-- `m * 10^e` is below `floatBound` (the alternative of `NumOk`'s open item). -/
def FloatFinite (m : Nat) (e : Int) : Prop :=
  if 0 ≤ e then m * 10 ^ e.toNat < floatBound else m < floatBound * 10 ^ (-e).toNat

def NumOk (t : List UInt8) : Prop :=
  ∃ i f x, NumText t i f x ∧ (f = [] → x = none → i.length ≤ 4300)

/-- A code point: below 0x110000 (surrogates included, as 'surrogatepass' decodes them). -/
def CodePoint (c : Nat) : Prop := c < 0x110000

/-- The UTF-8 bytes of a code point (a surrogate as the three bytes 'surrogatepass' takes). -/
def utf8 (c : Nat) : List UInt8 :=
  if c < 0x80 then [c.toUInt8]
  else if c < 0x800 then [(0xC0 + c / 0x40).toUInt8, (0x80 + c % 0x40).toUInt8]
  else if c < 0x10000 then
    [(0xE0 + c / 0x1000).toUInt8, (0x80 + c / 0x40 % 0x40).toUInt8, (0x80 + c % 0x40).toUInt8]
  else
    [(0xF0 + c / 0x40000).toUInt8, (0x80 + c / 0x1000 % 0x40).toUInt8,
      (0x80 + c / 0x40 % 0x40).toUInt8, (0x80 + c % 0x40).toUInt8]

/-- Four hexadecimal digits of either case and their value. -/
def Hex4 (h : List UInt8) (v : Nat) : Prop :=
  ∃ a b c d va vb vc vd, h = [a, b, c, d] ∧ hexVal a = some va ∧ hexVal b = some vb ∧
    hexVal c = some vc ∧ hexVal d = some vd ∧ v = ((va * 16 + vb) * 16 + vc) * 16 + vd

/-- One character of a string literal and the code point it stands for. -/
inductive Piece : List UInt8 → Nat → Prop
  | raw (c : Nat) : CodePoint c → 0x20 ≤ c → c ≠ 0x22 → c ≠ 0x5C → Piece (utf8 c) c
  | quote : Piece [0x5C, 0x22] 0x22
  | backslash : Piece [0x5C, 0x5C] 0x5C
  | slash : Piece [0x5C, 0x2F] 0x2F
  | backspace : Piece [0x5C, 0x62] 0x08
  | formfeed : Piece [0x5C, 0x66] 0x0C
  | newline : Piece [0x5C, 0x6E] 0x0A
  | carriage : Piece [0x5C, 0x72] 0x0D
  | tab : Piece [0x5C, 0x74] 0x09
  | unit (h : List UInt8) (c : Nat) : Hex4 h c → Piece (0x5C :: 0x75 :: h) c
  | pair (h₁ h₂ : List UInt8) (hi lo : Nat) : Hex4 h₁ hi → Hex4 h₂ lo → 0xD800 ≤ hi → hi < 0xDC00 →
      0xDC00 ≤ lo → lo < 0xE000 →
      Piece (0x5C :: 0x75 :: h₁ ++ 0x5C :: 0x75 :: h₂) (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00))

/-- `p` is a `\u` escape of a high surrogate and `rest` starts with one of a low surrogate:
Python joins the two (`Piece.pair`), so they are never read as two lone surrogates. -/
def PairSplit (p rest : List UInt8) : Prop :=
  ∃ h₁ h₂ hi lo r, p = 0x5C :: 0x75 :: h₁ ∧ Hex4 h₁ hi ∧ 0xD800 ≤ hi ∧ hi < 0xDC00 ∧
    rest = 0x5C :: 0x75 :: h₂ ++ r ∧ Hex4 h₂ lo ∧ 0xDC00 ≤ lo ∧ lo < 0xE000

/-- The characters between the quotes of a string literal. -/
inductive Chars : List UInt8 → List Nat → Prop
  | nil : Chars [] []
  | cons (p rest : List UInt8) (c : Nat) (cs : List Nat) : Piece p c → Chars rest cs →
      ¬ PairSplit p rest → Chars (p ++ rest) (c :: cs)

/-- A string literal and its code points. -/
def StrLit (b : List UInt8) (cs : List Nat) : Prop := ∃ body, b = 0x22 :: body ++ [0x22] ∧ Chars body cs

mutual
/-- `Value d t v`: the bytes `t` are exactly one JSON value `v`, nested at most `d` deep. -/
inductive Value : Nat → List UInt8 → Json → Prop
  | null (d : Nat) : Value d (bytesOf "null") .null
  | tru (d : Nat) : Value d (bytesOf "true") (.bool true)
  | fls (d : Nat) : Value d (bytesOf "false") (.bool false)
  | num (d : Nat) (t : List UInt8) : NumOk t → Value d t (.num t)
  | str (d : Nat) (b : List UInt8) (cs : List Nat) : StrLit b cs → Value d b (.str cs)
  | emptyArr (d : Nat) (w : List UInt8) : Ws w → Value (d + 1) (0x5B :: w ++ [0x5D]) (.arr [])
  | arr (d : Nat) (b : List UInt8) (xs : List Json) : Items d b xs → Value (d + 1) (0x5B :: b ++ [0x5D]) (.arr xs)
  | emptyObj (d : Nat) (w : List UInt8) : Ws w → Value (d + 1) (0x7B :: w ++ [0x7D]) (.obj [])
  | obj (d : Nat) (b : List UInt8) (kvs : List (List Nat × Json)) : Members d b kvs →
      Value (d + 1) (0x7B :: b ++ [0x7D]) (.obj kvs)
/-- The elements of a non-empty array, with the blanks and commas between them. -/
inductive Items : Nat → List UInt8 → List Json → Prop
  | one (d : Nat) (w₁ t w₂ : List UInt8) (v : Json) : Ws w₁ → Value d t v → Ws w₂ →
      Items d (w₁ ++ t ++ w₂) [v]
  | cons (d : Nat) (w₁ t w₂ rest : List UInt8) (v : Json) (vs : List Json) : Ws w₁ → Value d t v →
      Ws w₂ → Items d rest vs → Items d (w₁ ++ t ++ w₂ ++ 0x2C :: rest) (v :: vs)
/-- The members of a non-empty object. -/
inductive Members : Nat → List UInt8 → List (List Nat × Json) → Prop
  | one (d : Nat) (w₁ k w₂ w₃ t w₄ : List UInt8) (kc : List Nat) (v : Json) : Ws w₁ → StrLit k kc →
      Ws w₂ → Ws w₃ → Value d t v → Ws w₄ → Members d (w₁ ++ k ++ w₂ ++ 0x3A :: w₃ ++ t ++ w₄) [(kc, v)]
  | cons (d : Nat) (w₁ k w₂ w₃ t w₄ rest : List UInt8) (kc : List Nat) (v : Json)
      (kvs : List (List Nat × Json)) : Ws w₁ → StrLit k kc → Ws w₂ → Ws w₃ → Value d t v → Ws w₄ →
      Members d rest kvs → Members d (w₁ ++ k ++ w₂ ++ 0x3A :: w₃ ++ t ++ w₄ ++ 0x2C :: rest) ((kc, v) :: kvs)
end

/-- The slice `d` holds exactly the JSON value `v`. -/
def Holds (d : JsonDoc) (v : Json) : Prop := ∃ k, Value k (slice d) v

/-- The UTF-8 byte order mark. -/
def bom : List UInt8 := [0xEF, 0xBB, 0xBF]

/-- No surrogate encoded in UTF-8 (`ED` then `A0`-`BF`): what a strict decoder of a file refuses.
In a text of `Value`, such bytes can stand only for a surrogate. -/
def NoSurrogateBytes (t : List UInt8) : Prop := ∀ l x r, t = l ++ 0xED :: x :: r → x < 0xA0

/-- A whole text from `src` that the Lean reads as the JSON value `v`: for an answer an optional
byte order mark; blanks, one value nested at most `Checker.jsonDepth src` deep, blanks; for a file
no encoded surrogate. -/
def Text (src : JsonSource) (b : List UInt8) (v : Json) : Prop :=
  ∃ pre w₁ t w₂, b = pre ++ w₁ ++ t ++ w₂ ∧ (pre = [] ∨ src = .answer ∧ pre = bom) ∧
    Ws w₁ ∧ Ws w₂ ∧ Value (jsonDepth src) t v ∧ (src = .file → NoSurrogateBytes t)

/-! ## The transport (transport.py:42-52, 101-124) -/

/-- ASCII lower case of a byte. -/
def lowerB (b : UInt8) : UInt8 := if 0x41 ≤ b ∧ b ≤ 0x5A then b + 32 else b

/-- The ASCII characters that Python's `str.strip()` removes: 0x09-0x0D, 0x1C-0x20. -/
def isPyBlank (b : UInt8) : Bool := (0x09 ≤ b && b ≤ 0x0D) || (0x1C ≤ b && b ≤ 0x20)

/-- `strip()` restricted to ASCII blanks. -/
def stripB (v : List UInt8) : List UInt8 := ((v.dropWhile isPyBlank).reverse.dropWhile isPyBlank).reverse

/-- httpx joins repeated headers with `, `. -/
def joinValues : List (List UInt8) → List UInt8
  | [] => []
  | [v] => v
  | v :: vs => v ++ [0x2C, 0x20] ++ joinValues vs

/-- `_read_capped`'s test (transport.py:45): no `Content-Encoding`, or one whose joined value,
stripped and lower-cased, is empty or `identity`. Only ASCII blanks are stripped and only ASCII
letters lowered: a value that needs Python's other blanks (0x85, 0xA0 when httpx decodes headers as
Latin-1) is refused by the Lean, a listed difference (DIS-22). No non-ASCII character lowers to an
ASCII letter of `identity`. -/
def EncodingOk (hs : List (List UInt8 × List UInt8)) : Prop :=
  let vals := (hs.filter (fun h => h.1.map lowerB == bytesOf "content-encoding")).map Prod.snd
  vals = [] ∨ (stripB (joinValues vals)).map lowerB = [] ∨
    (stripB (joinValues vals)).map lowerB = bytesOf "identity"

/-- An answer that came out of `httpAnswer`, as every answer the shell gives does. -/
def FromWire (a : Answer) : Prop := ∃ r, httpAnswer r = a

/-! ## The shape checks (chain.py:20-53, 115-151) -/

/-- ASCII lower case of a code point. No code point outside ASCII lowers, in Python 3.13's
`str.lower()`, to a text holding one of `0-9`, `a-f`, `x`, so this is `lower()` for every pattern below. -/
def lowerC (c : Nat) : Nat := if 0x41 ≤ c ∧ c ≤ 0x5A then c + 32 else c

/-- A lower-case hexadecimal digit. -/
def isHexLower (c : Nat) : Bool := (0x30 ≤ c && c ≤ 0x39) || (0x61 ≤ c && c ≤ 0x66)

/-- The value of a lower-case hexadecimal digit. -/
def hexDigitVal (c : Nat) : Nat := if c ≤ 0x39 then c - 0x30 else c - 0x61 + 10

/-- The value of lower-case hexadecimal digits. -/
def hexNatOf (cs : List Nat) : Nat := cs.foldl (fun n c => 16 * n + hexDigitVal c) 0

/-- The bytes of lower-case hexadecimal digits, two per byte. -/
def hexBytesOf : List Nat → List UInt8
  | a :: b :: rest => (16 * hexDigitVal a + hexDigitVal b).toUInt8 :: hexBytesOf rest
  | _ => []

/-- `quantity` (chain.py:30-33): a string whose lower case matches
`0x(0|[1-9a-f][0-9a-f]{0,63})`, read as hexadecimal. -/
def quantityOf : Json → Option Nat
  | .str cs =>
    match cs.map lowerC with
    | 0x30 :: 0x78 :: rest =>
      if rest = [0x30] ∨ (rest ≠ [] ∧ rest.length ≤ 64 ∧ rest.head? ≠ some 0x30 ∧ rest.all isHexLower = true)
      then some (hexNatOf rest) else none
    | _ => none
  | _ => none

/-- `hash32` (chain.py:36-39): `0x[0-9a-f]{64}` on the lower case; the 32 bytes. -/
def hash32Of : Json → Option (List UInt8)
  | .str cs =>
    match cs.map lowerC with
    | 0x30 :: 0x78 :: rest =>
      if rest.length = 64 ∧ rest.all isHexLower = true then some (hexBytesOf rest) else none
    | _ => none
  | _ => none

/-- `data` (chain.py:42-45): `0x(?:[0-9a-f]{2})*` on the lower case; the bytes. -/
def dataOf : Json → Option (List UInt8)
  | .str cs =>
    match cs.map lowerC with
    | 0x30 :: 0x78 :: rest =>
      if rest.length % 2 = 0 ∧ rest.all isHexLower = true then some (hexBytesOf rest) else none
    | _ => none
  | _ => none

/-- `address` (chain.py:48-51): `0x[0-9a-f]{40}` on the lower case; the lower-cased text. -/
def addressOf : Json → Option (List UInt8)
  | .str cs =>
    match cs.map lowerC with
    | 0x30 :: 0x78 :: rest =>
      if rest.length = 40 ∧ rest.all isHexLower = true
      then some ((0x30 :: 0x78 :: rest).map (fun c => c.toUInt8)) else none
    | _ => none
  | _ => none

/-- All present, or `none`. -/
def optAll {α : Type} : List (Option α) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some x :: xs => (optAll xs).map (x :: ·)

/-- A field's value, `null` when the key is missing (`doc.get(key)`). -/
def get (v : Json) (k : String) : Json := (v.field (codesOf k)).getD .null

/-- `_block` (chain.py:115-123) under the strict subset: `null` is absent; an object whose
`transactions` is a list, with `number`, `hash`, `timestamp` (at most `maxTimestamp`, where the
Python raises: DIS-2), every listed hash, and `baseFeePerGas` when present and not null; anything
else is malformed. The view: number, hash, timestamp in seconds, the listed hashes. -/
def blockOf (v : Json) : Read (Nat × List UInt8 × Nat × List (List UInt8)) :=
  match v with
  | .null => .absent
  | _ =>
    match v.field (codesOf "transactions") with
    | some (.arr xs) =>
      let baseOk : Bool := match get v "baseFeePerGas" with
        | .null => true
        | b => (quantityOf b).isSome
      match quantityOf (get v "number"), hash32Of (get v "hash"), quantityOf (get v "timestamp"),
          optAll (xs.map hash32Of) with
      | some n, some h, some ts, some hs =>
        if baseOk = true ∧ ts ≤ maxTimestamp then .ok (n, h, ts, hs) else .malformed
      | _, _, _, _ => .malformed
    | _ => .malformed

/-- `_listed` (chain.py:126-130): an object with `hash`, `from`, `nonce`, and `type` (`0x0` when
the key is missing). The view: hash, lower-cased sender text, nonce, type. -/
def listedOf (v : Json) : Option (List UInt8 × List UInt8 × Nat × Nat) :=
  match v with
  | .obj _ =>
    let ty := match v.field (codesOf "type") with
      | none => some 0
      | some t => quantityOf t
    match hash32Of (get v "hash"), addressOf (get v "from"), quantityOf (get v "nonce"), ty with
    | some h, some s, some n, some t => some (h, s, n, t)
    | _, _, _, _ => none
  | _ => none

/-- `_full_block` (chain.py:133-140) under the strict subset, as `blockOf` with every listed
transaction through `listedOf`. -/
def fullBlockOf (v : Json) : Read (Nat × List UInt8 × Nat × List (List UInt8 × List UInt8 × Nat × Nat)) :=
  match v with
  | .null => .absent
  | _ =>
    match v.field (codesOf "transactions") with
    | some (.arr xs) =>
      match quantityOf (get v "number"), hash32Of (get v "hash"), quantityOf (get v "timestamp"),
          optAll (xs.map listedOf) with
      | some n, some h, some ts, some ls => if ts ≤ maxTimestamp then .ok (n, h, ts, ls) else .malformed
      | _, _, _, _ => .malformed
    | _ => .malformed

/-- `_receipt` (chain.py:143-151): `null` is absent; an object with all seven fields well formed;
else malformed. The view includes the transaction hash, status, block number, block hash and index. -/
def receiptOf (v : Json) : Read (Nat × Nat × List UInt8 × Nat × List UInt8) :=
  match v with
  | .null => .absent
  | .obj _ =>
    match hash32Of (get v "transactionHash"), quantityOf (get v "status"),
        quantityOf (get v "blockNumber"), hash32Of (get v "blockHash"),
        quantityOf (get v "transactionIndex"), quantityOf (get v "gasUsed"),
        quantityOf (get v "effectiveGasPrice") with
    | some tx, some st, some n, some bh, some i, some _, some _ => .ok (st, n, bh, i, tx)
    | _, _, _, _, _, _, _ => .malformed
  | _ => .malformed

/-- A reader's result through a view that may fail (a failed view is malformed). -/
def viewRead {α β : Type} (f : α → Option β) : Read α → Read β
  | .absent => .absent
  | .ok x => match f x with
    | some y => .ok y
    | none => .malformed
  | .malformed => .malformed

/-- The view of a Lean block: its listed hashes read with `hash32`. -/
def blockView (b : Block) : Option (Nat × List UInt8 × Nat × List (List UInt8)) :=
  (optAll (b.transactions.map hash32)).map (fun hs => (b.number, b.hash, b.timestamp, hs))

/-- The view of a Lean listed transaction. -/
def listedView (l : Listed) : List UInt8 × List UInt8 × Nat × Nat := (l.hash, l.sender, l.nonce, l.type)

/-- The view of a Lean full block. -/
def fullBlockView (b : FullBlock) :
    Option (Nat × List UInt8 × Nat × List (List UInt8 × List UInt8 × Nat × Nat)) :=
  (optAll (b.transactions.map (fun s => (readListed s).map listedView))).map
    (fun ls => (b.number, b.hash, b.timestamp, ls))

/-- The view of a Lean receipt. -/
def receiptView (r : Receipt) : Option (Nat × Nat × List UInt8 × Nat × List UInt8) :=
  some (r.status, r.blockNumber, r.blockHash, r.transactionIndex, r.txHash)

/-! ## Questions (chain.py:154-190; spec section 1.1) -/

/-- The request body httpx sends: `{"jsonrpc":"2.0","id":1,"method":M,"params":P}`, compact,
keys in this order (spec section 1.1, seen on the wire in m0's out_05). -/
def envelope (method params : List UInt8) : List UInt8 :=
  [0x7B] ++ bytesOf "\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"" ++ method ++ bytesOf "\",\"params\":" ++
    params ++ [0x7D]

/-- `false` or `true`. -/
def boolText (b : Bool) : List UInt8 := if b then bytesOf "true" else bytesOf "false"

/-- A block tag as `_tag` sends it: `"finalized"`, or `hex(n)`. -/
def tagText : BlockTag → List UInt8
  | .finalized => bytesOf "\"finalized\""
  | .num n => bytesOf "\"0x" ++ hexNat n ++ bytesOf "\""

/-- The body of each question (chain.py:174-190). The nonce question sends the evidence's
sender text verbatim (checks.py:129; . -/
def body : Question → List UInt8
  | .chainId => envelope (bytesOf "eth_chainId") (bytesOf "[]")
  | .block t full => envelope (bytesOf "eth_getBlockByNumber") ([0x5B] ++ tagText t ++ [0x2C] ++ boolText full ++ [0x5D])
  | .receipt h => envelope (bytesOf "eth_getTransactionReceipt") (bytesOf "[\"0x" ++ hexEncode h ++ bytesOf "\"]")
  | .nonce s => envelope (bytesOf "eth_getTransactionCount") (bytesOf "[\"" ++ s ++ bytesOf "\",\"finalized\"]")

/-- Whether a question is the nonce question. -/
def isNonce : Question → Bool
  | .nonce _ => true
  | _ => false

/-- Whether a question is a receipt question. -/
def isReceipt : Question → Bool
  | .receipt _ => true
  | _ => false

/-- The heights of the full-block questions, in order. -/
def fullHeights : List Question → List Nat
  | [] => []
  | .block (.num n) true :: qs => n :: fullHeights qs
  | _ :: qs => fullHeights qs

/-! ## The evidence (independent.py:82-113) -/

/-- The sender's 20 bytes, from `0x` and 40 digits of either case. -/
def senderBytes (t : SignedTx) : Option (List UInt8) := hexBytes (t.sender.drop 2)

/-- The commitment recomputed from the digest and the opening is the file's (independent.py:82-84). -/
def Matches (e : Evidence) : Prop := commitment e.documentSha256 e.opening = .ok e.commitment

/-- What verify reaches the chain check with (independent.py:90-99): a transaction and an
inclusion, a matching commitment, a signer history that is absent or lists the sender, and the
conversions of :97-99 done: the chain id `cid`, the signed bytes `raw`, the block number `n` and
the index `i`. -/
def Prepared (e : Evidence) (st : Option (List StatedTime)) (t : SignedTx) (inc : Inclusion)
    (cid : Nat) (raw : List UInt8) (n i : Nat) : Prop :=
  e.transaction = some t ∧ e.inclusion = some inc ∧ Matches e ∧ st ≠ some [] ∧
    pyInt e.network.chainId = some cid ∧ hexBytes t.raw = some raw ∧
    pyInt inc.blockNumber = some n ∧ pyInt inc.transactionIndex = some i

/-- The environment locate gets from verify (independent.py:108-110). -/
def locEnv (t : SignedTx) (cid : Nat) (s20 pl raw : List UInt8)
    (others : List (List UInt8)) (n back ahead : Nat) : LocateEnv :=
  { chainId := cid, sender := t.sender, sender20 := s20, expected := pl, raw := raw, others := others,
    statedNumber := n, back := back, ahead := ahead }

/-- fresh_check's four questions after its identity questions stand at `p` in `qs`, with
well-formed answers that pass every test of checks.py:44-54: the heads `before` and `after` are
at most one block apart on a decrease, the block `n` is at or below both, the receipt has status 1 and names the block
`n`, the hash `bh` and the index `i`, and the block `blk` has the hash `bh` and lists `th` at `i`.
The block number and receipt transaction hash must answer the questions here too. -/
def FreshPassed (qs : List Question) (ans : List Answer) (p : Nat) (th : List UInt8) (n : Nat)
    (bh : List UInt8) (i : Nat) (blk : Block) : Prop :=
  ∃ d0 d1 d2 d3 hd rc hd',
    qs.drop p = [.block .finalized false, .receipt th, .block (.num n) false, .block .finalized false] ∧
    ans[p]? = some (.result d0) ∧ readBlock d0 = .ok hd ∧
    ans[p + 1]? = some (.result d1) ∧ readReceipt d1 = .ok rc ∧
    ans[p + 2]? = some (.result d2) ∧ readBlock d2 = .ok blk ∧
    ans[p + 3]? = some (.result d3) ∧ readBlock d3 = .ok hd' ∧
    (hd.number ≤ hd'.number ∨ hd.number = hd'.number + 1) ∧
    (hd.number = hd'.number → hd.hash = hd'.hash) ∧ n ≤ hd.number ∧ n ≤ hd'.number ∧
    blk.number = n ∧ rc.txHash = th ∧
    rc.status = 1 ∧ rc.blockNumber = n ∧ rc.blockHash = bh ∧ rc.transactionIndex = i ∧
    blk.hash = bh ∧ blk.txAt i = some th

/-- The confirmed outcomes (independent.py:37). -/
def Confirmed (o : Outcome) : Prop := o = .pdfConfirmed ∨ o = .digestConfirmed ∨ o = .confirmedNoFile

/-- A result without its `checkedAt`. -/
def dropCheckedAt (r : Report) : Report := { r with chain := { r.chain with checkedAt := none } }

/-! ## The command (independent.py:160-194) -/

/-- A missing field path denotes the top-level evidence object. -/
def notEvidenceText (loc : List UInt8) : List UInt8 :=
  if loc.isEmpty then bytesOf "Expected an evidence object at the top level.\n"
  else bytesOf "This is not evidence this checker can read: " ++ loc ++
    bytesOf " is not as the protocol requires." ++ [0x0A]

/-- The note of independent.py:187-191 : only for decoded early evidence and a result with an inclusion; a changed hash wins
over a changed height; a block replaced at the same height gives no note. -/
def note (e : Evidence) (r : Report) : List UInt8 :=
  if e.isEarly = true ∧ r.chain.finality ≠ .noInclusion then
    match r.chain.transactionHash, e.transaction, e.inclusion with
    | some h, some t, some inc =>
      if h ≠ t.hash then
        bytesOf " The transaction hash is different. The new hash is 0x" ++ hexEncode h ++ bytesOf "."
      else
        match r.chain.blockNumber with
        | some n =>
          if decText n ≠ inc.blockNumber then
            bytesOf " It moved to block " ++ decText n ++ bytesOf " after this file was made; the date is that block's."
          else []
        | none => []
    | _, _, _ => []
  else []

/-- The files of a run that reads them all without failure, as `main` does (independent.py:163-174):
the evidence (bytes `b`, scanned to `j`); then the `--pdf` file's digest, or the `--sha256` text,
or nothing when both document options are absent. A supplied signer file needs a
nonempty name and a non-null scan `js`. `doc` is the document verify gets, `evs` the shell's events,
`acts` the actions with their events. -/
def FilesOk (a : Args) (evs : List Event) (acts : List (Action × Event)) (j : JsonDoc)
    (doc : Option Document) (sj : Option JsonDoc) : Prop :=
  ∃ b evDoc actDoc evSig actSig,
    evs = [.file (.bytes b)] ++ evDoc ++ evSig ∧
    acts = [(.readFile a.evidence, .file (.bytes b))] ++ actDoc ++ actSig ∧
    scanJson .file b = some j ∧
    ((∃ p dg, a.pdf = some p ∧ p ≠ [] ∧ evDoc = [.digest (.digest dg)] ∧
        actDoc = [(.hashFile p, .digest (.digest dg))] ∧ doc = some ⟨.pdf, dg⟩) ∨
     (a.pdf = none ∧ evDoc = [] ∧ actDoc = [] ∧
       ((∃ s dg, a.sha256 = some s ∧ s ≠ [] ∧ digestOfText s = some dg ∧ doc = some ⟨.digest, dg⟩) ∨
        (a.sha256 = none ∧ doc = none)))) ∧
    ((∃ p bs js, a.signers = some p ∧ p ≠ [] ∧ evSig = [.file (.bytes bs)] ∧
        actSig = [(.readFile p, .file (.bytes bs))] ∧ scanJson .file bs = some js ∧ js.isNull = false ∧ sj = some js) ∨
     (a.signers = none ∧ evSig = [] ∧ actSig = [] ∧ sj = none))

/-- The signer history verify gets (independent.py:89): none without a signers file or without a
transaction; else what `signerStarts` gives. -/
def StartsOk (e : Evidence) (sj : Option JsonDoc) (st : Option (List StatedTime)) : Prop :=
  match sj, e.transaction with
  | some js, some t => signerStarts js e.network.chainId t.sender = .ok st
  | _, _ => st = none

/-! ### Dates: the one form both readers share -/

/-- An ASCII digit's value. -/
def digitN (c : Nat) : Option Nat := if 0x30 ≤ c ∧ c ≤ 0x39 then some (c - 0x30) else none

/-- Two ASCII digits' value. -/
def num2 (a b : Nat) : Option Nat :=
  match digitN a, digitN b with
  | some x, some y => some (10 * x + y)
  | _, _ => none

/-- A leap year of the proleptic Gregorian calendar (Python's `datetime`). -/
def isLeap (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

/-- The days of month `m` of year `y`. -/
def daysIn (y m : Nat) : Nat :=
  if m = 2 then (if isLeap y then 29 else 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- The days from 1970-01-01 to the date `y-m-d` (`y` at least 1), negative before it
(H. Hinnant's `days_from_civil`). -/
def daysFromCivil (y m d : Nat) : Int :=
  let y' := if m ≤ 2 then y - 1 else y
  let era := y' / 400
  let yoe := y' % 400
  let mp := (m + 9) % 12
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  Int.ofNat (era * 146097 + doe) - 719468

/-- The microseconds of a fraction of 1 to 6 digits (`.5` is 500000). -/
def fracMicros (f : List Nat) : Nat := f.foldl (fun n c => 10 * n + (c - 0x30)) 0 * 10 ^ (6 - f.length)

/-- **The date form**. `timeOf cs` reads the code points `cs` of a JSON
string as
`YYYY-MM-DDTHH:MM:SS[.f]` then `Z`, or `+HH:MM` / `-HH:MM`, or nothing,
with a year 0001-9999, a month 01-12, a day of that month, hours 00-23, minutes and seconds
00-59, 1 to 6 fraction digits, and an offset of hours 00-23 and minutes 00-59. With `Z` or an
offset it is an instant (`StatedTime.aware`, microseconds from 1970-01-01T00:00:00Z); with none it
is a time without offset (`StatedTime.naive`, counted the same way). Every text of this form is
read with the same meaning by pydantic (`inclusion.blockTime`, `generatedAt`,
`finality.checkedAt`; protocol.py:93, 103, 133) and by `datetime.fromisoformat` after
`.replace("Z", "+00:00")` (`activeFrom`, independent.py:73): probe of 14 Dec, Python 3.13.16
. Both readers accept more (pydantic: numbers of seconds or
milliseconds, a blank, `_` or lower-case `t` between date and time, lower-case `z`, `+0000`, no
seconds, 7 or more fraction digits, a comma; `fromisoformat`: week dates, `+01`, offsets with
seconds, `+05:60`,...): the Lean refuses those. The service writes `YYYY-MM-DDTHH:MM:SSZ` (all 445 recorded vectors but the
deliberate variations). -/
def timeOf (cs : List Nat) : Option StatedTime :=
  match cs with
  | y1 :: y2 :: y3 :: y4 :: 0x2D :: mo1 :: mo2 :: 0x2D :: d1 :: d2 :: 0x54 ::
      h1 :: h2 :: 0x3A :: mi1 :: mi2 :: 0x3A :: s1 :: s2 :: rest =>
    match num2 y1 y2, num2 y3 y4, num2 mo1 mo2, num2 d1 d2, num2 h1 h2, num2 mi1 mi2, num2 s1 s2 with
    | some ya, some yb, some mo, some d, some h, some mi, some sec =>
      let y := 100 * ya + yb
      let (frac, tz) : List Nat × List Nat :=
        match rest with
        | 0x2E :: r => (r.takeWhile (fun c => (digitN c).isSome), r.dropWhile (fun c => (digitN c).isSome))
        | _ => ([], rest)
      let fracOk : Bool := match rest with
        | 0x2E :: _ => 1 ≤ frac.length && frac.length ≤ 6
        | _ => true
      if 1 ≤ y ∧ 1 ≤ mo ∧ mo ≤ 12 ∧ 1 ≤ d ∧ d ≤ daysIn y mo ∧ h ≤ 23 ∧ mi ≤ 59 ∧ sec ≤ 59 ∧ fracOk = true then
        let loc : Int := (daysFromCivil y mo d * 86400 + Int.ofNat (h * 3600 + mi * 60 + sec)) * 1000000 +
          Int.ofNat (fracMicros frac)
        match tz with
        | [] => some (.naive loc)
        | [0x5A] => some (.aware loc)
        | [sg, oh1, oh2, 0x3A, om1, om2] =>
          match num2 oh1 oh2, num2 om1 om2 with
          | some oh, some om =>
            if oh ≤ 23 ∧ om ≤ 59 ∧ (sg = 0x2B ∨ sg = 0x2D) then
              let off : Int := Int.ofNat (oh * 3600 + om * 60) * 1000000
              some (.aware (if sg = 0x2B then loc - off else loc + off))
            else none
          | _, _ => none
        | _ => none
      else none
    | _, _, _, _, _, _, _ => none
  | _ => none

/-! ### Numbers -/

/-! ### The `--rpc` value -/

/-- An ASCII letter. -/
def isAlphaB (b : UInt8) : Bool := (0x41 ≤ b && b ≤ 0x5A) || (0x61 ≤ b && b ≤ 0x7A)

/-- An ASCII upper-case letter. -/
def isUpperB (b : UInt8) : Bool := 0x41 ≤ b && b ≤ 0x5A

/-- A hexadecimal digit of either case. -/
def isHexB (b : UInt8) : Bool := (hexVal b).isSome

/-- A character a path or query may hold in the Lean's ask class: RFC 3986's unreserved
characters, the sub-delimiters but `'`, and `:`, `@`, `/`, `?` (a `%` only as `%` and two
hexadecimal digits: `pathOk`). Not: blanks, control characters, `"`, `'`, `\`, `#`, `[`, `]`,
`{`, `}`, `|`, `^`, `` ` ``, `<`, `>`, non-ASCII. -/
def isPathChar (b : UInt8) : Bool :=
  isAlphaB b || isDigit b || (bytesOf "-._~!$&()*+,;=:@/?").contains b

/-- A path and query of the ask class. -/
def pathOk : List UInt8 → Bool
  | [] => true
  | 0x25 :: a :: c :: rest => isHexB a && isHexB c && pathOk rest
  | c :: rest => isPathChar c && pathOk rest

/-- The parts of a text between the separator `sep`. -/
def splitOn (sep : UInt8) (h : List UInt8) : List (List UInt8) :=
  h.foldr (fun b acc => if b = sep then [] :: acc else
    match acc with
    | p :: ps => (b :: p) :: ps
    | [] => [[b]]) [[]]

/-- The parts of a text between dots. -/
def dotParts (h : List UInt8) : List (List UInt8) := splitOn 0x2E h

/-- The segments of a path between slashes. -/
def slashParts (h : List UInt8) : List (List UInt8) := splitOn 0x2F h

/-- A host of the ask class: letters, digits, `.`, `-`, `_`, not empty; four dot-separated groups
of 1 to 3 digits (which httpx reads as an IPv4 address and refuses with `InvalidURL` when a group
is above 255 or has a leading zero) only if each group is `0` or 1-255 without a leading zero.
No IPv6 literal (`[...]`: the Lean's own limit). -/
def hostOk (h : List UInt8) : Bool :=
  h != [] && h.all (fun b => isAlphaB b || isDigit b || b = 0x2E || b = 0x2D || b = 0x5F) &&
    (let ps := dotParts h
     if ps.length = 4 && ps.all (fun p => 1 ≤ p.length && p.length ≤ 3 && p.all isDigit) then
       ps.all (fun p => p = [0x30] || (p.head? != some 0x30 && digitsVal p ≤ 255))
     else true)

/-- A port of the ask class: 1 to 5 digits, 1-65535. -/
def portOk (p : List UInt8) : Bool :=
  1 ≤ p.length && p.length ≤ 5 && p.all isDigit && 1 ≤ digitsVal p && digitsVal p ≤ 65535

/-- An authority of the ask class: a host, then optionally `:` and a port. No user information
(`@`: the Lean's own limit). -/
def authOk (a : List UInt8) : Bool :=
  match a.span (· != 0x3A) with
  | (h, []) => hostOk h
  | (h, _ :: p) => hostOk h && portOk p

/-- A character of an RFC 3986 scheme after its first letter. -/
def isSchemeChar (b : UInt8) : Bool := isAlphaB b || isDigit b || b = 0x2B || b = 0x2D || b = 0x2E

/-- A URL's scheme and the text after its `:`, when it starts with one (a letter, then letters,
digits, `+`, `-`, `.`). -/
def splitScheme (u : List UInt8) : Option (List UInt8 × List UInt8) :=
  match u.span isSchemeChar with
  | (s, 0x3A :: rest) =>
    match s with
    | c :: _ => if isAlphaB c then some (s, rest) else none
    | [] => none
  | _ => none

/-- `http` or `https`, in any letter case (httpx lower-cases the scheme). -/
def isHttpScheme (s : List UInt8) : Bool :=
  s.map lowerB == bytesOf "http" || s.map lowerB == bytesOf "https"

/-- `ws` or `wss`, in any letter case: httpx asks them as HTTP; the Lean does not (curl reads them
as WebSocket): the Lean's own limit. -/
def isWsScheme (s : List UInt8) : Bool :=
  s.map lowerB == bytesOf "ws" || s.map lowerB == bytesOf "wss"

/-- The authority and the path-and-query after `//`. -/
def splitAuthority (rest : List UInt8) : List UInt8 × List UInt8 :=
  rest.span (fun b => b != 0x2F && b != 0x3F)

/-- `http` or `https`, in lower case only, for the ask class. -/
def isAskScheme (s : List UInt8) : Bool := s == bytesOf "http" || s == bytesOf "https"

/-- A path (before any `?`) with no segment `.` or `..`: httpx removes such segments otherwise
than RFC 3986 does (`/a/.` becomes `/a`, not `/a/`; probe of 14 Dec), so the Lean does not ask
there (its own limit). -/
def noDotSegment (p : List UInt8) : Bool :=
  let path := p.takeWhile (· != 0x3F)
  (slashParts path).all (fun g => g != [0x2E] && g != [0x2E, 0x2E])

/-- An authority as the ask class writes it: a host of `hostOk` with no upper-case letter (httpx
lower-cases it), then optionally `:` and a port of `portOk` with no leading zero and other than
the scheme's default `dflt` (httpx rewrites both: `:08545` is sent as `8545`; `:80` is dropped from
`Host` or kept depending on the scheme's case). -/
def askAuthOk (dflt : Nat) (a : List UInt8) : Bool :=
  match a.span (· != 0x3A) with
  | (h, []) => hostOk h && !h.any isUpperB
  | (h, _ :: p) => hostOk h && !h.any isUpperB && portOk p && p.head? != some 0x30 && digitsVal p != dflt

/-- **The ask syntax**. The length check in rpc_spec applies
before this predicate. `scheme://authority[path][?query]` with the scheme
`http` or `https` in lower case, an authority of `askAuthOk`, a path and query of `pathOk` and no
dot segment. On these httpx connects to the host and port as written (the scheme's default, 80 or
443, when none is given) and sends the request line `POST target HTTP/1.1` with the path and
query as written (`/` for an empty path) and `Host:` the authority as written: probe of 14 Dec
through httpx 0.28.1's own transport with a recording network backend, no network, on 2,018
generated values of the class, no difference. That curl sends
the same is test T6's to show. -/
def RpcAsk (u : List UInt8) : Bool :=
  match splitScheme u with
  | some (s, 0x2F :: 0x2F :: rest) =>
    isAskScheme s && (askAuthOk (if s == bytesOf "https" then 443 else 80) (splitAuthority rest).1 &&
      pathOk (splitAuthority rest).2 && noDotSegment (splitAuthority rest).2)
  | _ => false

/-- **The unreachable syntax**. Within the client length
limits in rpc_spec, these are values on which httpx raises
`UnsupportedProtocol` before any connection, so that the Python answers `unavailable`,
`provider_unreachable`, exit 2 (transport.py:115; chain.py:171-172), and the Lean mirrors it
without asking (the behaviour of the Python's own code: same answer, no question):
  - the empty value;
  - a scheme then `//`: for `http`/`https` with an empty authority (`http://`, `http:///x`); for
    another scheme (not `ws`/`wss`) with an empty authority or one of `authOk`; then a path and
    query of `pathOk`;
  - a scheme then no `//` (`http:example.com`, `localhost:8545`, `ftp:x`; not `ws`/`wss`), then
    a text of `pathOk`;
  - no scheme, no `:` and not starting with `//` (`example.com`, `-`, `-1`), all of `pathOk`.
Probe of 14 Dec, as `RpcAsk`. -/
def RpcUnreachable (u : List UInt8) : Bool :=
  u.isEmpty ||
  (match splitScheme u with
   | some (s, 0x2F :: 0x2F :: rest) =>
     let a := (splitAuthority rest).1
     let p := (splitAuthority rest).2
     if isHttpScheme s then a.isEmpty && pathOk p
     else !isWsScheme s && (a.isEmpty || authOk a) && pathOk p
   | some (s, rest) => !isWsScheme s && pathOk rest
   | none => !u.contains 0x3A && !(u.take 2 == [0x2F, 0x2F]) && pathOk u)

/-- **`Spec.RpcAdmitted` and the three syntax classes**.
After the length check in rpc_spec the classes are `ask` on `RpcAsk`; `unreachable` on `RpcUnreachable`; `refuse` on every other value (the
two classes are disjoint: `RpcAsk` needs a non-empty host after `http(s)://`). Of the refused
values, those on which httpx raises (`InvalidURL`: a control character, a tab or DEL anywhere, a
port that is not a number, an IPv4-like host above 255, `http://[::1`; or a port above 65535) are
a library accident ; those the Python asks at (a blank, `"`, `'`, `\`, `#`,
`{`, `|`, non-ASCII, user information, an IPv6 literal, `ws://`, port 0 or empty,...) or answers
`unreachable` for are the Lean's own limit. -/
def rpcClassOf (u : List UInt8) : RpcClass :=
  if RpcAsk u then .ask else if RpcUnreachable u then .unreachable else .refuse

/-- URL syntax for a question, before the length check in rpc_spec. -/
def RpcAdmitted (u : List UInt8) : Prop := rpcClassOf u = .ask

/-! ### The command line -/

/-- An option of `baif-verify` by its full name (independent.py:150-159). -/
inductive OptName where
  | rpc
  | pdf
  | sha256
  | signers
  | searchBack
  | searchAhead
  deriving DecidableEq

/-- The option's full name. -/
def OptName.text : OptName → List UInt8
  | .rpc => bytesOf "--rpc"
  | .pdf => bytesOf "--pdf"
  | .sha256 => bytesOf "--sha256"
  | .signers => bytesOf "--signers"
  | .searchBack => bytesOf "--search-back"
  | .searchAhead => bytesOf "--search-ahead"

/-- One item of a command line: the positional `evidence`; an option with its value, as
`--opt value` (`joined = false`) or `--opt=value`; `-h` or `--help`. -/
inductive ArgItem where
  | pos (v : List UInt8)
  | opt (n : OptName) (v : List UInt8) (joined : Bool)
  | help (long : Bool)

/-- The arguments an item stands for. -/
def ArgItem.tokens : ArgItem → List (List UInt8)
  | .pos v => [v]
  | .opt n v false => [n.text, v]
  | .opt n v true => [n.text ++ [0x3D] ++ v]
  | .help false => [bytesOf "-h"]
  | .help true => [bytesOf "--help"]

/-- The command line of the items. -/
def argvOf (items : List ArgItem) : List (List UInt8) := items.flatMap ArgItem.tokens

/-- An argument argparse takes as a value, not an option: it does not start with `-` (the empty
text included). -/
def plain (v : List UInt8) : Bool := v.head? != some 0x2D

/-- Whether an item's separate value is plain (a joined value may be anything). -/
def ArgItem.valuePlain : ArgItem → Bool
  | .pos v => plain v
  | .opt _ v false => plain v
  | _ => true

def decNat (v : List UInt8) : Option Nat :=
  if v ≠ [] ∧ v.length ≤ 4300 ∧ v.all isDigit then some (digitsVal v) else none

/-- Whether a numeric option's value is a number (each is converted when argparse reads it). -/
def ArgItem.numberOk : ArgItem → Bool
  | .opt .searchBack v _ => (decNat v).isSome
  | .opt .searchAhead v _ => (decNat v).isSome
  | _ => true

/-- The value of the last occurrence of option `n` (argparse keeps the last). -/
def lastOpt (items : List ArgItem) (n : OptName) : Option (List UInt8) :=
  items.foldl (fun acc it => match it with
    | .opt m v _ => if m = n then some v else acc
    | _ => acc) none

/-- The positional values. -/
def positionals (items : List ArgItem) : List (List UInt8) :=
  items.filterMap (fun it => match it with
    | .pos v => some v
    | _ => none)

/-- Whether an item is `-h` or `--help`. -/
def ArgItem.isHelp : ArgItem → Bool
  | .help _ => true
  | _ => false

/-- The value of a numeric option, or its default. -/
def numberOr (items : List ArgItem) (n : OptName) (dflt : Nat) : Nat :=
  match lastOpt items n with
  | some v => (decNat v).getD 0
  | none => dflt

/-- The items of an ordinary command line, before the range check: no help, every separate value
plain, every numeric value a number, exactly one positional, `--rpc` given, not both `--pdf` and
`--sha256` (argparse's mutually exclusive group, even with empty values). -/
def argsShape (items : List ArgItem) : Bool :=
  items.all (fun it => !it.isHelp && it.valuePlain && it.numberOk) &&
  (positionals items).length == 1 && (lastOpt items .rpc).isSome &&
  !((lastOpt items .pdf).isSome && (lastOpt items .sha256).isSome)

/-- **`parseArgs`'s rule**: the `Args` of an ordinary command line, with
the defaults `SEARCH_BACK = 8` and `SEARCH_AHEAD = 64` (checks.py:69; independent.py:155-159),
the last of repeated options after every document value passed, and an empty
`--signers` kept as `some []` (rejected by A4). -/
def argsOf (items : List ArgItem) : Args :=
  { evidence := (positionals items).headD [],
    rpc := (lastOpt items .rpc).getD [],
    pdf := lastOpt items .pdf,
    sha256 := lastOpt items .sha256,
    signers := lastOpt items .signers,
    back := numberOr items .searchBack searchBack,
    ahead := numberOr items .searchAhead searchAhead }

/-- Help and document errors act in argument order. A repeated option
cannot hide an empty value. -/
inductive ArgStop where
  | help
  | empty (pdf : Bool)

def ArgStop.parsed : ArgStop → Parsed
  | .help => .help
  | .empty pdf => .usage (ReportContract.emptyDocument pdf)

def firstStop (items : List ArgItem) : Option ArgStop :=
  items.foldl (fun prior it => match prior with
    | some stop => some stop
    | none => match it with
      | .help _ => some .help
      | .opt .pdf [] _ => some (.empty true)
      | .opt .sha256 [] _ => some (.empty false)
      | _ => none) none

/-- The message of the range error (independent.py:162), after `baif-verify: error: `. -/
def rangeMessage : List UInt8 := bytesOf "--search-back and --search-ahead take 0 to 7200 blocks"

/-- A help flag with plain surrounding values. Before it, numbers must
be well formed and the two document options cannot both occur.
An earlier empty document value still wins. -/
def HelpFirst (items : List ArgItem) : Prop :=
  ∃ pre l post, items = pre ++ ArgItem.help l :: post ∧
    pre.all (fun it => it.valuePlain && it.numberOk) = true ∧ post.all ArgItem.valuePlain = true ∧
    ¬ ((lastOpt pre .pdf).isSome = true ∧ (lastOpt pre .sha256).isSome = true)

/-! ### The `--sha256` text -/

/-- Python's `str.isspace` (Python 3.13): the blanks `strip()` removes. -/
def isPySpace (c : Nat) : Bool :=
  (0x09 ≤ c && c ≤ 0x0D) || (0x1C ≤ c && c ≤ 0x20) || c == 0x85 || c == 0xA0 || c == 0x1680 ||
    (0x2000 ≤ c && c ≤ 0x200A) || c == 0x2028 || c == 0x2029 || c == 0x202F || c == 0x205F ||
    c == 0x3000

/-- Strict UTF-8 decoding: the code points, or `none` for bytes that are not UTF-8 (overlong
forms, surrogates, above 0x10FFFF). Python decodes the process's arguments so, mapping other
bytes to lone surrogates (`surrogateescape`), which no rule below accepts. -/
def utf8Decode : List UInt8 → Option (List Nat)
  | [] => some []
  | b :: rest =>
    if b < 0x80 then (utf8Decode rest).map (b.toNat :: ·)
    else match rest with
      | c1 :: r1 =>
        if 0xC2 ≤ b ∧ b ≤ 0xDF ∧ 0x80 ≤ c1 ∧ c1 ≤ 0xBF then
          (utf8Decode r1).map (((b.toNat - 0xC0) * 0x40 + (c1.toNat - 0x80)) :: ·)
        else match r1 with
          | c2 :: r2 =>
            let v3 := ((b.toNat - 0xE0) * 0x40 + (c1.toNat - 0x80)) * 0x40 + (c2.toNat - 0x80)
            if 0xE0 ≤ b ∧ b ≤ 0xEF ∧ 0x80 ≤ c1 ∧ c1 ≤ 0xBF ∧ 0x80 ≤ c2 ∧ c2 ≤ 0xBF ∧
                0x800 ≤ v3 ∧ ¬ (0xD800 ≤ v3 ∧ v3 < 0xE000) then
              (utf8Decode r2).map (v3 :: ·)
            else match r2 with
              | c3 :: r3 =>
                let v4 := (((b.toNat - 0xF0) * 0x40 + (c1.toNat - 0x80)) * 0x40 + (c2.toNat - 0x80)) * 0x40 +
                  (c3.toNat - 0x80)
                if 0xF0 ≤ b ∧ b ≤ 0xF4 ∧ 0x80 ≤ c1 ∧ c1 ≤ 0xBF ∧ 0x80 ≤ c2 ∧ c2 ≤ 0xBF ∧
                    0x80 ≤ c3 ∧ c3 ≤ 0xBF ∧ 0x10000 ≤ v4 ∧ v4 < 0x110000 then
                  (utf8Decode r3).map (v4 :: ·)
                else none
              | [] => none
          | [] => none
      | [] => none

/-- `bytes.fromhex` on a text (Python 3.13): pairs of hexadecimal digits, with ASCII blanks
(space, tab, line feed, vertical tab, form feed, carriage return) skipped before each pair and at
the end, never inside a pair; any other character raises. -/
def fromhexSpec : List Nat → Option (List UInt8)
  | [] => some []
  | c :: rest =>
    if c == 0x20 || (0x09 ≤ c && c ≤ 0x0D) then fromhexSpec rest
    else match rest with
      | d :: rest' =>
        if c < 0x80 ∧ d < 0x80 then
          match hexVal c.toUInt8, hexVal d.toUInt8 with
          | some x, some y => (fromhexSpec rest').map ((16 * x + y).toUInt8 :: ·)
          | _, _ => none
        else none
      | [] => none

/-- **`digestOfText`'s rule**: `bytes.fromhex(text.strip().lower())`
(independent.py:170) on the argument's bytes: decoded as UTF-8, Python's blanks stripped at both
ends (`isPySpace`, the non-ASCII ones too), ASCII letters lowered (no non-ASCII code point lowers
to an ASCII hexadecimal digit or blank: probe of 14 Dec, every code point), then `fromhexSpec`.
Only a 32-byte fingerprint is accepted. -/
def digestOfTextSpec (t : List UInt8) : Option (List UInt8) :=
  (utf8Decode t).bind (fun cs =>
    (fromhexSpec (((cs.dropWhile isPySpace).reverse.dropWhile isPySpace).reverse.map lowerC)).filter
      (fun dg => dg.length == 32))

/-! ### The printed result -/

/-- At least `n` decimal digits, with leading zeros. -/
def padDec (n v : Nat) : List UInt8 :=
  let d := decText v
  List.replicate (n - d.length) 0x30 ++ d

/-- The date of a day count from 1970-01-01 (H. Hinnant's `civil_from_days`): year, month, day. -/
def civilFromDays (days : Nat) : Nat × Nat × Nat :=
  let z := days + 719468
  let era := z / 146097
  let doe := z % 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  (yoe + era * 400 + (if m ≤ 2 then 1 else 0), m, d)

/-- A moment as pydantic writes an aware UTC `datetime` in JSON mode: `YYYY-MM-DDTHH:MM:SSZ`, with
`.ffffff` (always six digits) only when the microseconds are not zero. Probe of 14 Dec (pydantic of
the reference's venv) and the 445 vectors' stdout. -/
def timeText (t : Moment) : List UInt8 :=
  let secs := t / 1000000
  let us := t % 1000000
  let (y, m, d) := civilFromDays (secs / 86400)
  let s := secs % 86400
  padDec 4 y ++ [0x2D] ++ padDec 2 m ++ [0x2D] ++ padDec 2 d ++ [0x54] ++ padDec 2 (s / 3600) ++ [0x3A] ++
    padDec 2 (s / 60 % 60) ++ [0x3A] ++ padDec 2 (s % 60) ++
    (if us = 0 then [] else [0x2E] ++ padDec 6 us) ++ [0x5A]

/-- A JSON string of ASCII text that needs no escape. -/
def jstr (b : List UInt8) : List UInt8 := [0x22] ++ b ++ [0x22]

/-- An optional value: `null`, or the text. -/
def jopt {α : Type} (f : α → List UInt8) : Option α → List UInt8
  | none => bytesOf "null"
  | some x => f x

/-- One member line of an object nested `n` deep under `indent=1`. -/
def member (n : Nat) (k v : List UInt8) : List UInt8 :=
  List.replicate n 0x20 ++ jstr k ++ bytesOf ": " ++ v

/-- Lines joined with `,` and a line feed (`json.dumps`'s item separator with an indent). -/
def joinLines : List (List UInt8) → List UInt8
  | [] => []
  | [l] => l
  | l :: ls => l ++ [0x2C, 0x0A] ++ joinLines ls

/-- **The printed result**: the bytes of `json.dumps({"outcome": o,
"result": r.model_dump(by_alias=True, mode="json")}, indent=1)` (independent.py:184), without
`print`'s newline. Keys in the models' field order (protocol.py:165-192), camelCase aliases,
`null` for absent values, `true`/`false`, `chainId` and `blockNumber` as decimal strings, hashes
as `0x` and lower-case hexadecimal, dates as `timeText`. Every string is ASCII that needs no
escape (names, digits, hexadecimal). Checked against the stdout of the 445 recorded vectors by a
Python mirror. -/
def resultText (o : Outcome) (r : Report) : List UInt8 :=
  let hex0x := fun (h : List UInt8) => jstr (bytesOf "0x" ++ hexEncode h)
  let doc := match r.document with
    | none => bytesOf "null"
    | some d => bytesOf "{\n" ++ joinLines [member 3 (bytesOf "inputKind") (jstr d.inputKind.name),
        member 3 (bytesOf "digestMatches") (boolText d.digestMatches)] ++ bytesOf "\n  }"
  let c := r.chain
  let chain := joinLines [
    member 3 (bytesOf "status") (jstr c.status.name),
    member 3 (bytesOf "finality") (jstr c.finality.name),
    member 3 (bytesOf "reason") (jopt (fun x => jstr x.name) c.reason),
    member 3 (bytesOf "checkedAt") (jopt (fun t => jstr (timeText t)) c.checkedAt),
    member 3 (bytesOf "chainId") (jopt (fun n => jstr (decText n)) c.chainId),
    member 3 (bytesOf "transactionHash") (jopt hex0x c.transactionHash),
    member 3 (bytesOf "blockNumber") (jopt (fun n => jstr (decText n)) c.blockNumber),
    member 3 (bytesOf "blockHash") (jopt hex0x c.blockHash),
    member 3 (bytesOf "provisionalTime") (jopt (fun t => jstr (timeText t)) c.provisionalTime),
    member 3 (bytesOf "recordedTime") (jopt (fun t => jstr (timeText t)) c.recordedTime)]
  bytesOf "{\n" ++ joinLines [member 1 (bytesOf "outcome") (jstr o.name),
    member 1 (bytesOf "result") (bytesOf "{\n" ++ joinLines [
      member 2 (bytesOf "document") doc,
      member 2 (bytesOf "commitment") (bytesOf "{\n" ++ member 3 (bytesOf "matches") (boolText r.commitment.matched) ++
        bytesOf "\n  }"),
      member 2 (bytesOf "chain") (bytesOf "{\n" ++ chain ++ bytesOf "\n  }"),
      member 2 (bytesOf "evidenceReady") (boolText r.evidenceReady)] ++ bytesOf "\n }")] ++ bytesOf "\n}"

/-- The Python's reason codes (checks.py, independent.py; spec section 2.3), for `W8`. -/
def reasonCode : ChainReason → String
  | .noInclusionInBackup => "no_inclusion_in_backup"
  | .senderNotInSignerHistory => "sender_not_in_signer_history"
  | .signature => "signature"
  | .network => "network"
  | .payload => "payload"
  | .intent => "intent"
  | .blockTime => "block_time"
  | .contradictsFinalizedHistory => "contradicts_finalized_history"
  | .execution => "execution"
  | .nonceUsedByOtherTransaction => "nonce_used_by_other_transaction"
  | .notFinal => "not_final"
  | .notInFinalHistory => "not_in_final_history"
  | .pruned => "pruned"
  | .inconsistentView => "inconsistent_view"
  | .notLocated => "not_located"
  | .usedBeforeWindow => "used_before_window"
  | .nonceUsedByUnreadableTransaction => "nonce_used_by_unreadable_transaction"
  | .malformedAnswer => "malformed_answer"
  | .wrongNetwork => "wrong_network"
  | .providerUnreachable => "provider_unreachable"

/-- The Lean's own names of the refusal sites (DIS-27: one line naming the site), for `W9`. -/
def refusalCode : Refusal → String
  | .evidenceFile => "evidence_file"
  | .pdfFile => "pdf_file"
  | .signersFile => "signers_file"
  | .signersShape => "signers_shape"
  | .transactionRaw => "transaction_raw"
  | .attemptRaw => "attempt_raw"
  | .integerDigits => "integer_digits"
  | .chainIdZero => "chain_id_zero"
  | .naiveActiveFrom => "naive_active_from"
  | .rpcUrl => "rpc_url"

/-- A JSON string's code points. -/
def strOf : Json → Option (List Nat)
  | .str cs => some cs
  | _ => none

/-- Whether a value is the string `s` (code points). -/
def isStr (v : Json) (s : List Nat) : Bool :=
  match v with
  | .str cs => cs == s
  | _ => false

/-- Whether a value is the number written `t`. -/
def isNum (v : Json) (t : List UInt8) : Bool :=
  match v with
  | .num u => u == t
  | _ => false

/-- An ASCII digit, as a code point. -/
def isDigitC (c : Nat) : Bool := 0x30 ≤ c && c ≤ 0x39

/-- The bytes of ASCII code points. -/
def asciiOf (cs : List Nat) : List UInt8 := cs.map (·.toUInt8)

/-- `_QUANTITY`, `^(0|[1-9][0-9]*)$` (protocol.py:28): the text's bytes. -/
def quantityText (v : Json) : Option (List UInt8) :=
  match strOf v with
  | some cs =>
    if cs = [0x30] ∨ (cs.head?.any (fun c => 0x31 ≤ c && c ≤ 0x39) = true ∧ cs.all isDigitC = true)
    then some (asciiOf cs) else none
  | none => none

/-- `_HEX32`, `^[0-9a-f]{64}$` (protocol.py:25): the 32 bytes. -/
def hex32Text (v : Json) : Option (List UInt8) :=
  match strOf v with
  | some cs => if cs.length = 64 ∧ cs.all isHexLower = true then some (hexBytesOf cs) else none
  | none => none

/-- `_ETH_HASH`, `^0x[0-9a-f]{64}$` (protocol.py:26): the 32 bytes. -/
def ethHashText (v : Json) : Option (List UInt8) :=
  match strOf v with
  | some (0x30 :: 0x78 :: cs) => if cs.length = 64 ∧ cs.all isHexLower = true then some (hexBytesOf cs) else none
  | _ => none

/-- `_ADDRESS`, `^0x[0-9a-fA-F]{40}$` (protocol.py:27): the text as written. -/
def addressText (v : Json) : Option (List UInt8) :=
  match strOf v with
  | some (0x30 :: 0x78 :: cs) =>
    if cs.length = 40 ∧ cs.all (fun c => isHexLower (lowerC c)) = true then some (asciiOf (0x30 :: 0x78 :: cs))
    else none
  | _ => none

/-- `raw` (protocol.py:80): `^0x02[0-9a-f]+$`, at most 1024 characters: the digits after `0x`. -/
def rawText (v : Json) : Option (List UInt8) :=
  match strOf v with
  | some (0x30 :: 0x78 :: 0x30 :: 0x32 :: cs) =>
    if cs ≠ [] ∧ cs.all isHexLower = true ∧ cs.length + 4 ≤ 1024 then some (asciiOf (0x30 :: 0x32 :: cs)) else none
  | _ => none

/-- A date in the one form of `timeOf`. -/
def dateText (v : Json) : Option StatedTime := (strOf v).bind timeOf

/-- `network.name` (protocol.py:73): 1 to 40 code points, none a lone surrogate. -/
def nameOk (v : Json) : Bool :=
  match strOf v with
  | some cs => 1 ≤ cs.length && cs.length ≤ 40 && cs.all (fun c => c < 0xD800 || 0xE000 ≤ c)
  | none => false

/-- A field of a model: its camelCase alias and its own snake_case name (the same text for a
one-word field). -/
structure FieldName where
  camel : String
  snake : String

/-- One-word field. -/
def FieldName.one (s : String) : FieldName := ⟨s, s⟩

/-- Whether the members hold the key `k`. -/
def hasKey (kvs : List (List Nat × Json)) (k : String) : Bool := kvs.any (fun kv => kv.1 == codesOf k)

/-- The value of a field: the last member under its alias, else the last under its own name
(`json.loads` keeps the last of duplicate keys). -/
def fieldVal (kvs : List (List Nat × Json)) (f : FieldName) : Option Json :=
  if hasKey kvs f.camel then (Json.obj kvs).field (codesOf f.camel) else (Json.obj kvs).field (codesOf f.snake)

/-- `extra="forbid"` (protocol.py:69): every key is a field's alias, or a field's own name whose
alias is absent. -/
def keysOk (fs : List FieldName) (kvs : List (List Nat × Json)) : Bool :=
  kvs.all (fun kv => fs.any (fun f => kv.1 == codesOf f.camel || (kv.1 == codesOf f.snake && !hasKey kvs f.camel)))

/-- An optional field (`X | None = None`): absent or `null` is `some none`; else the value read by
`r`, or `none` (invalid). -/
def optField {α : Type} (kvs : List (List Nat × Json)) (f : FieldName) (r : Json → Option α) : Option (Option α) :=
  match fieldVal kvs f with
  | none => some none
  | some .null => some none
  | some x => (r x).map some

/-- A field with a fixed value and that value as default (`Literal[...] = ...`): absent, or that
string. -/
def fixedOk (kvs : List (List Nat × Json)) (f : FieldName) (s : String) : Bool :=
  match fieldVal kvs f with
  | none => true
  | some x => isStr x (codesOf s)

/-- `Network` (protocol.py:72-75). -/
def networkOf : Json → Option Network
  | .obj kvs =>
    if keysOk [.one "name", ⟨"chainId", "chain_id"⟩, ⟨"genesisHash", "genesis_hash"⟩] kvs ∧
        (fieldVal kvs (.one "name")).any nameOk = true then
      match (fieldVal kvs ⟨"chainId", "chain_id"⟩).bind quantityText,
          optField kvs ⟨"genesisHash", "genesis_hash"⟩ ethHashText with
      | some cid, some g => some ⟨cid, g⟩
      | _, _ => none
    else none
  | _ => none

/-- `SignedTransaction` (protocol.py:78-83); `nonce` is validated and not kept. -/
def signedTxOf : Json → Option SignedTx
  | .obj kvs =>
    if keysOk [.one "raw", .one "hash", .one "sender", .one "nonce"] kvs ∧
        ((fieldVal kvs (.one "nonce")).bind quantityText).isSome = true then
      match (fieldVal kvs (.one "raw")).bind rawText, (fieldVal kvs (.one "hash")).bind ethHashText,
          (fieldVal kvs (.one "sender")).bind addressText with
      | some r, some h, some s => some ⟨r, h, s⟩
      | _, _, _ => none
    else none
  | _ => none

/-- `Inclusion` (protocol.py:86-95); `gasUsed` and `effectiveGasPrice` validated, not kept. -/
def inclusionOf : Json → Option Inclusion
  | .obj kvs =>
    if keysOk [⟨"blockNumber", "block_number"⟩, ⟨"blockHash", "block_hash"⟩,
          ⟨"transactionIndex", "transaction_index"⟩, ⟨"blockTime", "block_time"⟩, ⟨"gasUsed", "gas_used"⟩,
          ⟨"effectiveGasPrice", "effective_gas_price"⟩] kvs ∧
        ((fieldVal kvs ⟨"gasUsed", "gas_used"⟩).bind quantityText).isSome = true ∧
        ((fieldVal kvs ⟨"effectiveGasPrice", "effective_gas_price"⟩).bind quantityText).isSome = true then
      match (fieldVal kvs ⟨"blockNumber", "block_number"⟩).bind quantityText,
          (fieldVal kvs ⟨"blockHash", "block_hash"⟩).bind ethHashText,
          (fieldVal kvs ⟨"transactionIndex", "transaction_index"⟩).bind quantityText,
          (fieldVal kvs ⟨"blockTime", "block_time"⟩).bind dateText with
      | some n, some h, some i, some t => some ⟨n, h, i, t⟩
      | _, _, _, _ => none
    else none
  | _ => none

/-- `FinalityObservation` (protocol.py:98-104), validated; only its presence is kept. -/
def finalityOk : Json → Bool
  | .obj kvs =>
    keysOk [⟨"finalizedBlockNumber", "finalized_block_number"⟩, ⟨"finalizedBlockHash", "finalized_block_hash"⟩,
        ⟨"checkedAt", "checked_at"⟩, .one "providers"] kvs &&
      ((fieldVal kvs ⟨"finalizedBlockNumber", "finalized_block_number"⟩).bind quantityText).isSome &&
      ((fieldVal kvs ⟨"finalizedBlockHash", "finalized_block_hash"⟩).bind ethHashText).isSome &&
      ((fieldVal kvs ⟨"checkedAt", "checked_at"⟩).bind dateText).isSome &&
      (match fieldVal kvs (.one "providers") with
       | some (.arr ps) => 1 ≤ ps.length && ps.length ≤ 4 && ps.all (fun p => (strOf p).isSome)
       | _ => false)
  | _ => false

/-- `AttemptSummary` (protocol.py:107-111): the attempt's `transaction.raw` digits after `0x`. -/
def attemptOf : Json → Option (List UInt8)
  | .obj kvs =>
    if keysOk [.one "transaction", .one "outcome"] kvs ∧
        (fieldVal kvs (.one "outcome")).any (fun o => [codesOf "replaced", codesOf "failed", codesOf "pending",
          codesOf "unknown"].any (fun s => isStr o s)) = true then
      ((fieldVal kvs (.one "transaction")).bind signedTxOf).map SignedTx.raw
    else none
  | _ => none

/-- `package_kind` (protocol.py:122). -/
def kindOf (v : Json) : Option PackageKind :=
  if isStr v (codesOf "evidence") then some .evidence
  else if isStr v (codesOf "evidence_before_finality") then some .evidenceBeforeFinality
  else if isStr v (codesOf "pending_record_backup") then some .pendingRecordBackup
  else none

/-- The fields of `Receipt` (protocol.py:122-133). -/
def receiptFields : List FieldName :=
  [⟨"packageKind", "package_kind"⟩, .one "protocol", ⟨"commitmentDomain", "commitment_domain"⟩,
    ⟨"documentSha256", "document_sha256"⟩, .one "opening", .one "commitment", .one "network",
    .one "transaction", .one "inclusion", .one "finality", ⟨"otherAttempts", "other_attempts"⟩,
    ⟨"generatedAt", "generated_at"⟩]

/-- **`validateEvidence`'s rule**: the `Evidence` that `Receipt.model_validate`
accepts, with the Lean's one date form (DIS-28), or `none` where it raises. The kind matches the
content (protocol.py:136-143): `evidence` exactly when the transaction, the inclusion and the
finality are all there; `evidence_before_finality` needs the transaction and the inclusion.
Key spelling is discarded after validation. -/
def evidenceOf : Json → Option Evidence
  | .obj kvs =>
    if keysOk receiptFields kvs ∧ fixedOk kvs (.one "protocol") "baif-timestamp-ethereum-v1" = true ∧
        fixedOk kvs ⟨"commitmentDomain", "commitment_domain"⟩
          "424149462d54494d455354414d502f636f6d6d69746d656e742f763100" = true ∧
        ((fieldVal kvs ⟨"generatedAt", "generated_at"⟩).bind dateText).isSome = true then
      match (fieldVal kvs ⟨"packageKind", "package_kind"⟩).bind kindOf,
          (fieldVal kvs ⟨"documentSha256", "document_sha256"⟩).bind hex32Text,
          (fieldVal kvs (.one "opening")).bind hex32Text, (fieldVal kvs (.one "commitment")).bind hex32Text,
          (fieldVal kvs (.one "network")).bind networkOf,
          optField kvs (.one "transaction") signedTxOf, optField kvs (.one "inclusion") inclusionOf,
          optField kvs (.one "finality") (fun x => if finalityOk x then some () else none),
          (match fieldVal kvs ⟨"otherAttempts", "other_attempts"⟩ with
           | none => some []
           | some (.arr xs) => optAll (xs.map attemptOf)
           | some _ => none) with
      | some k, some dg, some op, some cm, some nw, some tx, some inc, some fin, some others =>
        let complete := tx.isSome && inc.isSome && fin.isSome
        if (k = .evidence ↔ complete = true) ∧ (k = .evidenceBeforeFinality → tx.isSome ∧ inc.isSome) then
          some { kind := k, documentSha256 := dg, opening := op, commitment := cm, network := nw,
                 transaction := tx, inclusion := inc, hasFinality := fin.isSome, otherAttempts := others }
        else none
      | _, _, _, _, _, _, _, _, _ => none
    else none
  | _ => none

/-- `str()` of the history's `network.chainId` equals the evidence's chain id text `cid` (which
matches `^(0|[1-9][0-9]*)$`): a string equal to it, or an integer whose decimal form it is (`-0`
is the integer 0). A float (`1.0`, `1e0`), `true`, `null`, a list or an object never is (probe of
14 Dec). -/
def chainIdMatches (x : Json) (cid : List UInt8) : Bool :=
  isStr x (cid.map (·.toNat)) || isNum x cid || (isNum x (bytesOf "-0") && cid == bytesOf "0")

/-- One entry of the signer list, for the sender `sender` (ASCII): `.ok none` when its address is
another's, `.ok (some t)` when it is the sender's with the start `t`, `.error` where the Python
raises (an entry that is no object or has no `address`; an `address` that is no string; for the
sender's entry, an `activeFrom` missing, no string, or outside `timeOf`'s form: DIS-29). The
address is compared in lower case (no non-ASCII code point lowers to `0x` or a hexadecimal digit:
`lowerC` above). -/
def signerEntry (sender : List UInt8) : Json → Except Refusal (Option StatedTime)
  | .obj kvs =>
    match (Json.obj kvs).field (codesOf "address") with
    | some (.str a) =>
      if a.map lowerC == sender.map (fun b => lowerC b.toNat) then
        match (Json.obj kvs).field (codesOf "activeFrom") with
        | some (.str t) =>
          match timeOf t with
          | some st => .ok (some st)
          | none => .error .signersShape
        | _ => .error .signersShape
      else .ok none
    | _ => .error .signersShape
  | _ => .error .signersShape

/-- The entries in order, stopping at the first that raises. -/
def signerEntries (sender : List UInt8) : List Json → Except Refusal (List StatedTime)
  | [] => .ok []
  | x :: xs =>
    match signerEntry sender x with
    | .error why => .error why
    | .ok none => signerEntries sender xs
    | .ok (some t) => (signerEntries sender xs).map (t :: ·)

/-- **`signerStarts`'s rule**: the signers file's JSON `v`, for the evidence's
chain id text `cid` and sender text `sender` (independent.py:68-74, 89):
  - `null`: refused by the command and by the history reader.
  - not an object, or `network` there and not an object: `signers_shape` (`.get` on it raises);
  - `network.chainId` (absent: `None`) not matching `cid` (`chainIdMatches`): `.ok (some [])`,
    without reading `signers`;
  - else `signers` absent, `[]`, `{}` or `""`: no entry; a list: its entries in order
    (`signerEntries`); anything else (`null`, a number, `true`, a non-empty string or object,
    whose iteration raises or yields strings): `signers_shape`. -/
def signerStartsOf (v : Json) (cid sender : List UInt8) : Except Refusal (Option (List StatedTime)) :=
  match v with
  | .null => .error .signersShape
  | .obj kvs =>
    match (Json.obj kvs).field (codesOf "network") with
    | none => .ok (some [])
    | some (.obj nkvs) =>
      if ((Json.obj nkvs).field (codesOf "chainId")).any (fun x => chainIdMatches x cid) then
        match (Json.obj kvs).field (codesOf "signers") with
        | none => .ok (some [])
        | some (.arr xs) => (signerEntries sender xs).map some
        | some (.obj []) => .ok (some [])
        | some (.str []) => .ok (some [])
        | some _ => .error .signersShape
      else .ok (some [])
    | some _ => .error .signersShape
  | _ => .error .signersShape

/-! ### A listed transaction's signed bytes  -/

/-- What `Listed.signed` gives, without the fields `tooLong` carries. -/
inductive SignedView where
  | bytes (raw : List UInt8)
  | tooLong
  | malformed

/-- `Listed.signed`'s answer as a `SignedView`. -/
def signedView : Signed → SignedView
  | .bytes r => .bytes r
  | .tooLong _ => .tooLong
  | .malformed => .malformed

/-- An integer as RLP writes it: its minimal big-endian bytes. -/
def natItem (n : Nat) : Rlp.Item := .bytes (Rlp.natBytes n)

/-- The 20 bytes of an `addressOf` text (`0x` and 40 lower-case digits). -/
def addressBytes (a : List UInt8) : List UInt8 := hexBytesOf ((a.drop 2).map (·.toNat))

/-- An access list entry's storage keys as chain.py:80 iterates them: an array of `hash32`
strings; `""` and `{}` hold none; a non-empty object is refused under the strict subset (Python
iterates its keys: DIS-30, revision 8); anything else is malformed (Python raises
`TypeError`, or `hash32` refuses a one-character string). -/
def storageKeysOf : Json → Option (List (List UInt8))
  | .arr xs => optAll (xs.map hash32Of)
  | .str [] => some []
  | .obj [] => some []
  | _ => none

/-- One access list entry (chain.py:79-80): an object with `address` and `storageKeys` (a
missing key is `KeyError`, another value `TypeError`: both malformed). -/
def accessEntryOf (a : Json) : Option Rlp.Item :=
  match a with
  | .obj _ =>
    match a.field (codesOf "address"), a.field (codesOf "storageKeys") with
    | some ad, some sk =>
      match addressOf ad, storageKeysOf sk with
      | some t, some ks => some (.list [.bytes (addressBytes t), .list (ks.map .bytes)])
      | _, _ => none
    | _, _ => none
  | _ => none

/-- The `v` field chain.py:86 reads: `yParity` when present and not `null`, else `v`. -/
def yParityOf (v : Json) : Json :=
  match v.field (codesOf "yParity") with
  | some .null => get v "v"
  | some y => y
  | none => get v "v"

def signedOf (v : Json) (hash : List UInt8) (nonce type : Nat) : SignedView :=
  if type ≠ 2 then .malformed else
  match v.field (codesOf "accessList") with
  | some (.arr es) =>
    match optAll (es.map accessEntryOf), quantityOf (get v "chainId"),
        quantityOf (get v "maxPriorityFeePerGas"), quantityOf (get v "maxFeePerGas"),
        quantityOf (get v "gas"), addressOf (get v "to"), quantityOf (get v "value"),
        dataOf (get v "input"), quantityOf (yParityOf v), quantityOf (get v "r"),
        quantityOf (get v "s") with
    | some acc, some cid, some tip, some fee, some gas, some to, some val, some dat, some yv,
        some r, some s =>
      if r = 0 ∨ s = 0 then .malformed else
      let raw := 0x02 :: Rlp.encode (.list [natItem cid, natItem nonce, natItem tip, natItem fee,
        natItem gas, .bytes (addressBytes to), natItem val, .bytes dat, .list acc, natItem yv,
        natItem r, natItem s])
      if 512 < raw.length then .tooLong
      else if Keccak.keccak256 raw = hash then .bytes raw else .malformed
    | _, _, _, _, _, _, _, _, _, _, _ => .malformed
  | _ => .malformed

end Spec

open ProviderView

namespace Spec

/-- Two observations may not put one block hash at different heights.
At a repeated height compare absence, hash, time, ordered transaction digest
and any two reported fees. A later finalized height can lag any earlier one by at most one.
For a repeated transaction compare absence or the whole receipt. -/
def Compatible (old new : Observation) : Prop :=
  (match location old, location new with
   | some (n,h), some (m,k) => h = k → n = m
   | _, _ => True) ∧
  match old, new with
  | .block n x a f _, .block m y b g _ =>
    (f = true → g = true → n ≤ m + 1) ∧ (n = m → x = y ∧ (a ≠ none → b ≠ none → a = b))
  | .receipt h x, .receipt k y => h = k → x = y
  | _, _ => True

/-- Every occurrence of this transaction in a packed list must be at
the block hash and index reported by the receipt. -/
def OnlySlot (xs : ByteArray) (tx : Hash) (allowed : Option Nat) : Prop :=
  ∀ j, j < xs.size / 32 → (xs.extract (32 * j) (32 * j + 32)).data.toList = tx → allowed = some j

/-- Check both orders of reads and both block formats. The matching block
must have this transaction at the given index. No other position can hold
it. Two receipts at that index must have the same transaction hash. -/
def ReceiptIndex (q : Question) (d : JsonDoc) : Observation → Observation → Prop
  | .receipt tx (some (_, h, i, _)), .block _ (some (k, _, _)) _ _ pos =>
    (∀ xs, pos = some xs → OnlySlot xs tx (if h = k then some i else none)) ∧
    (h = k → match q with
      | .block _ false => ∃ b, readBlock d = .ok b ∧ b.txAt i = some tx
      | .block _ true => ∃ b, readFullBlock d = .ok b ∧
          (b.transactions[i]?).bind (hash32At · kHash) = some tx
      | _ => False)
  | .block _ (some (h, _, _)) _ _ (some xs), .receipt tx (some (_, k, i, _)) =>
    OnlySlot xs tx (if h = k then some i else none) ∧
    (h = k → 32 * i + 32 ≤ xs.size ∧ (xs.extract (32 * i) (32 * i + 32)).data.toList = tx)
  | .receipt tx (some (_, h, i, _)), .receipt ty (some (_, k, j, _)) =>
    h = k → i = j → tx = ty
  | _, _ => True

/-- If one attempt has a receipt and another has a missing receipt, the
latter may not also appear in a block listing. An isolated missing receipt
still follows the ordinary pruning rules. -/
def OtherAttempt (seen : History) : Observation → Observation → Prop
  | .receipt tx none, .receipt _ (some _) =>
    ∀ old ∈ seen, match old with
      | .block _ _ _ _ (some xs) => OnlySlot xs tx none
      | _ => True
  | .receipt tx none, .block _ _ _ _ (some xs) =>
    (∃ old ∈ seen, match old with
      | .receipt _ (some _) => True
      | _ => False) → OnlySlot xs tx none
  | _, _ => True

/-- Only a number requested explicitly binds the height. Shape failures
such as a missing identifier are covered separately by R9b and X14. -/
def WrongReply (q : Question) (d : JsonDoc) : Prop :=
  d.isNull = false ∧ match q with
  | .block (.num n) _ => ∃ m, quantityAt d kNumber = some m ∧ m ≠ n
  | .receipt h => ∃ k, hash32At d kTransactionHash = some k ∧ k ≠ h
  | _ => False

end Spec

end Checker.ChainRequirements

namespace Checker.CommandFacts

/-- The questions and answers in order, including only steps that were taken.
As in step, an event of the wrong kind counts as an unreachable node. -/
def exchanges (xs : List (Action × Event)) : List (Question × Answer) :=
  xs.filterMap fun
    | (.ask _ q, .answer a) => some (q, a)
    | (.ask _ q, _) => some (q, .unreachable)
    | _ => none

end Checker.CommandFacts
