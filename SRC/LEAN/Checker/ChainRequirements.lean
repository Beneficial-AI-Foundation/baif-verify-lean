/-
Requirements for the chain check, command and report. The definitions in Spec
describe the expected behaviour. The theorems concern the actual Lean functions.
Some formulas, such as date arithmetic, are shared. Agreement cannot reveal errors
common to both definitions. Times in reports are microseconds since 1970 UTC.
Question and answer indices refer to the order in which a run consumes them.
-/
module

public import Checker.Run
public import Checker.OutcomeLemmas
public import Checker.ChainLemmas
public import Checker.Protocol
public import Checker.Transaction
public import Checker.Keccak
public import Checker.Sha256StreamLemmas
-- Two lemmas unfold core's `Nat.toDigits` and `Nat.toDigitsCore` (Init/Data/Repr.lean): a
-- `module` file sees the body of a definition that is not exposed only through `import all`.
import all Init.Data.Repr

public section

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

-- Work with the suffix slice at each cursor.  A nonempty list exposes an
-- actual byte even when the document's stop is larger than the array.
private theorem reader_list (b : ByteArray) : b.toList = b.data.toList := by
  -- by induction on the bytes left (not with `ByteArray.toList.loop.induct`, whose auxiliary

  have aux (n : Nat) : ∀ (i : Nat) (r : List UInt8), b.size - i = n →
      ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    induction n with
    | zero =>
      intro i r hn
      have h : ¬ i < b.size := by omega
      rw [ByteArray.toList.loop.eq_1, ite_eq_right h,
        List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt h),
        List.append_nil]
    | succ n ih =>
      intro i r hn
      have h : i < b.size := by omega
      have hi : i < b.data.toList.length := by simpa using h
      have he : b.get! i = b.data.toList[i] := by
        rw [Array.getElem_toList]
        cases b
        exact getElem!_pos _ _ _
      rw [ByteArray.toList.loop.eq_1, ite_eq_left h, ih (i + 1) (b.get! i :: r) (by omega), he,
        List.reverse_cons, List.append_assoc, List.drop_eq_getElem_cons hi]
      rfl
  exact aux _ 0 [] rfl

private theorem reader_cons {b : ByteArray} {i n : Nat} {a : UInt8} {r : List UInt8}
    (h : slice ⟨b, i, n⟩ = a :: r) :
    i < n ∧ i < b.size ∧ Json.byteAt b n i = a ∧ slice ⟨b, i+1, n⟩ = r := by
  simp only [slice, reader_list] at h ⊢
  have hl := congrArg List.length h
  simp only [List.length_take, List.length_drop, Array.length_toList, ByteArray.size_data,
    List.length_cons] at hl
  have hi : i < n := by omega
  have hb : i < b.size := by omega
  rw [List.drop_eq_getElem_cons (by simpa using hb : i < b.data.toList.length),
    show n-i = n-(i+1)+1 by omega, List.take_succ_cons, Array.getElem_toList] at h
  rw [Json.byteAt, ite_eq_left hi, dite_eq_left hb]
  exact ⟨hi, hb, (List.cons.inj h).1, (List.cons.inj h).2⟩

private theorem reader_num_head {t : List UInt8} (h : NumOk t) :
    ∃ a r, t = a :: r ∧ (a = 45 ∨ isDigit a = true) := by
  obtain ⟨_, _, _, ⟨s, _, _, rfl, hs, hi, _⟩, _⟩ := h
  rcases hs with rfl | rfl
  · rcases hi with rfl | ⟨d, ds, rfl, hd, hu, _⟩
    · exact ⟨48, _, rfl, by decide⟩
    · refine ⟨d, _, rfl, .inr ?_⟩
      simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨UInt8.le_trans (by decide : (48 : UInt8) ≤ 49) hd, hu⟩
  · exact ⟨45, _, rfl, .inl rfl⟩

private theorem reader_bound {b : ByteArray} {i n : Nat} {t r : List UInt8}
    (h : slice ⟨b,i,n⟩ = t ++ r) : t.length ≤ n-i := by
  have hl := congrArg List.length h
  simp only [slice, List.length_take, List.length_append] at hl
  omega

private theorem reader_rest {b : ByteArray} {i n : Nat} {t r : List UInt8}
    (h : slice ⟨b,i,n⟩ = t ++ r) : slice ⟨b,i+t.length,n⟩ = r := by
  have he := congrArg (List.drop t.length) h
  simp only [slice, List.drop_take, List.drop_drop, Nat.sub_sub, List.drop_left] at he
  exact he

private theorem reader_slice {b : ByteArray} {i n : Nat} {t r : List UInt8}
    (h : slice ⟨b,i,n⟩ = t ++ r) : slice ⟨b,i,i+t.length⟩ = t := by
  have hl := reader_bound h
  have he := congrArg (List.take t.length) h
  simp only [slice, List.take_take, Nat.min_eq_left hl, List.take_left] at he
  simpa only [slice, Nat.add_sub_cancel_left] using he

private theorem reader_uncons {b : ByteArray} {i n : Nat} (hi : i < n) (hb : i < b.size) :
    slice ⟨b,i,n⟩ = Json.byteAt b n i :: slice ⟨b,i+1,n⟩ := by
  simp only [slice, reader_list, Json.byteAt, ite_eq_left hi, dite_eq_left hb]
  rw [List.drop_eq_getElem_cons (by simpa using hb : i < b.data.toList.length),
    show n-i = n-(i+1)+1 by omega, List.take_succ_cons, Array.getElem_toList]
  rfl

private theorem reader_nonzero {b : ByteArray} {i n : Nat} (h : Json.byteAt b n i ≠ 0) :
    i < n ∧ slice ⟨b,i,n⟩ = Json.byteAt b n i :: slice ⟨b,i+1,n⟩ := by
  unfold Json.byteAt at h
  split at h
  · split at h
    · exact ⟨by assumption, reader_uncons (by assumption) (by assumption)⟩
    · contradiction
  · contradiction

private theorem reader_byte {b : ByteArray} {i n : Nat} {r : List UInt8}
    (h : slice ⟨b,i,n⟩ = r) : Json.byteAt b n i = r.headD 0 := by
  cases r with
  | cons => exact (reader_cons h).2.2.1
  | nil =>
    by_cases hn : Json.byteAt b n i = 0
    · exact hn
    · rw [(reader_nonzero hn).2] at h
      contradiction

private theorem reader_safe_tail {s : Bool} {b : ByteArray} {i j n : Nat}
    (h : s = true → NoSurrogateBytes (slice ⟨b,i,n⟩)) (hij : i ≤ j) :
    s = true → NoSurrogateBytes (slice ⟨b,j,n⟩) := by
  intro hs l x r e
  apply h hs ((slice ⟨b,i,n⟩).take (j-i) ++ l) x r
  rw [List.append_assoc, ← e]
  conv => lhs; rw [← List.take_append_drop (j-i) (slice ⟨b,i,n⟩)]
  simp only [slice, List.drop_take, List.drop_drop,
    Nat.sub_sub, Nat.add_sub_of_le hij]

private theorem reader_safe_cons {a : UInt8} {r : List UInt8} (ha : a ≠ 237)
    (hr : NoSurrogateBytes r) : NoSurrogateBytes (a :: r) := by
  intro l x t e
  cases l with
  | nil => exact (ha (List.cons.inj e).1).elim
  | cons b l => exact hr l x t (List.cons.inj e).2

private theorem reader_start {d : Nat} {t : List UInt8} {v : Json} (hv : Value d t v) :
    ∃ a u, t = a :: u ∧ isWs a = false ∧ a ≠ 239 ∧ a ≠ 93 := by
  cases hv
  case num hn =>
    obtain ⟨a, u, rfl, ha⟩ := reader_num_head hn
    refine ⟨a, u, rfl, ?_⟩
    simp [isDigit, isWs, UInt8.le_iff_toNat_le, ← UInt8.toNat_inj, UInt8.toNat_ofNat] at ha ⊢
    omega
  case str hs =>
    obtain ⟨_, rfl, _⟩ := hs
    exact ⟨34, _, rfl, by decide⟩
  all_goals exact ⟨_, _, rfl, by decide⟩

-- Execute a raw character.  Only a three-byte sequence starting with ED
-- can require the file-specific check on the second byte.
private theorem reader_raw {b : ByteArray} {i n c : Nat} {s : Bool} {r : List UInt8}
    (hc : CodePoint c) (hlo : 32 ≤ c) (hq : c ≠ 34) (hb : c ≠ 92)
    (h : slice ⟨b,i,n⟩ = utf8 c ++ r) (hs : s = true → NoSurrogateBytes (slice ⟨b,i,n⟩)) :
    Json.strStep b s n i = .char c (i + (utf8 c).length) := by
  unfold CodePoint at hc
  rw [h] at hs
  unfold utf8 at h hs ⊢
  split at h <;> rename_i h₁
  · obtain ⟨hi, _, ha, _⟩ := reader_cons h
    rw [Json.strStep, ite_eq_left hi, ha, ite_eq_left h₁]
    have eq : c.toUInt8.toNat = c := by simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
    simp only [← UInt8.toNat_inj, UInt8.lt_iff_toNat_lt, eq, UInt8.toNat_ofNat]
    repeat' first | rfl | omega | split
  rw [ite_eq_right h₁] at hs ⊢
  split at h <;> rename_i h₂
  · obtain ⟨hi, _, ha, ht⟩ := reader_cons h
    obtain ⟨_, _, hx, _⟩ := reader_cons ht
    rw [Json.strStep, ite_eq_left hi, ha, ite_eq_left h₂]
    dsimp only
    suffices Json.utf8At b s n i (192 + c / 64).toUInt8 = .char c (i+2) by
      rw [this]
      simp only [← UInt8.toNat_inj, UInt8.lt_iff_toNat_lt, Nat.toUInt8_eq, UInt8.toNat_ofNat',
        UInt8.toNat_ofNat]
      repeat' first | rfl | omega | split
    rw [Json.utf8At, hx]
    simp only [Json.isCont, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
      Nat.toUInt8_eq, UInt8.toNat_ofNat', UInt8.toNat_ofNat]
    split
    · split
      · exact congrArg (fun v => Json.Chr.char v (i+2)) (by omega)
      · omega
    · omega
  rw [ite_eq_right h₂] at hs ⊢
  split at h <;> rename_i h₃
  · obtain ⟨hi, _, ha, ht⟩ := reader_cons h
    obtain ⟨_, _, hx, ht⟩ := reader_cons ht
    obtain ⟨_, _, hy, _⟩ := reader_cons ht
    rw [ite_eq_left h₃] at hs ⊢
    have hstrict : ¬ ((224 + c / 4096).toUInt8 = 237 ∧ s = true) ∨
        (128 + c / 64 % 64).toUInt8 < 160 := by
      by_cases ht : (224 + c / 4096).toUInt8 = 237 ∧ s = true
      case neg => exact .inl ht
      right
      obtain ⟨he, ht⟩ := ht
      apply hs ht [] _ ((128 + c % 64).toUInt8 :: r)
      simp [he]
    rw [Json.strStep, ite_eq_left hi, ha]
    dsimp only
    suffices Json.utf8At b s n i (224 + c / 4096).toUInt8 = .char c (i+3) by
      rw [this]
      simp only [← UInt8.toNat_inj, UInt8.lt_iff_toNat_lt, Nat.toUInt8_eq, UInt8.toNat_ofNat',
        UInt8.toNat_ofNat]
      repeat' first | rfl | omega | split
    rw [Json.utf8At, hx, hy]
    have hdiv : c / 64 / 64 = c / 4096 := Nat.div_div_eq_div_mul _ _ _
    simp only [Json.isCont, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
      UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj, apply_ite UInt8.toNat, Nat.toUInt8_eq,
      UInt8.toNat_ofNat', UInt8.toNat_ofNat] at hstrict ⊢
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [ite_eq_left (by
      (repeat' split) <;> try omega
      rcases hstrict with hn | hlt
      · exact (hn (by assumption)).elim
      · omega)]
    exact congrArg (fun v => Json.Chr.char v (i+3)) (by omega)
  · obtain ⟨hi, _, ha, ht⟩ := reader_cons h
    obtain ⟨_, _, hx, ht⟩ := reader_cons ht
    obtain ⟨_, _, hy, ht⟩ := reader_cons ht
    obtain ⟨_, _, hz, _⟩ := reader_cons ht
    rw [Json.strStep, ite_eq_left hi, ha, ite_eq_right h₃]
    dsimp only
    suffices Json.utf8At b s n i (240 + c / 262144).toUInt8 = .char c (i+4) by
      rw [this]
      simp only [← UInt8.toNat_inj, UInt8.lt_iff_toNat_lt, Nat.toUInt8_eq, UInt8.toNat_ofNat',
        UInt8.toNat_ofNat]
      repeat' first | rfl | omega | split
    rw [Json.utf8At, hx, hy, hz]
    have hd : c / 4096 / 64 = c / 262144 := Nat.div_div_eq_div_mul _ _ _
    have hdiv : c / 64 / 64 = c / 4096 := Nat.div_div_eq_div_mul _ _ _
    simp only [Json.isCont, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
      ← UInt8.toNat_inj, apply_ite UInt8.toNat, Nat.toUInt8_eq, UInt8.toNat_ofNat', UInt8.toNat_ofNat]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [ite_eq_left (by (repeat' split) <;> omega)]
    exact congrArg (fun v => Json.Chr.char v (i+4)) (by omega)

private theorem reader_hex_digit (a : UInt8) : Json.hexDigitVal a = hexVal a := by
  unfold Json.hexDigitVal hexVal
  split <;> try rfl
  split
  · rename_i h
    simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h
    exact congrArg some (by omega)
  split
  · rename_i h
    simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat] at h
    exact congrArg some (by omega)
  rfl

private theorem reader_hex {b : ByteArray} {i n c : Nat} {u r : List UInt8}
    (h : slice ⟨b,i,n⟩ = u ++ r) (hu : Hex4 u c) : Json.hex4 b n i = some c ∧ u.length = 4 := by
  obtain ⟨a, d, e, f, _, _, _, _, rfl, ha, hd, he, hf, rfl⟩ := hu
  obtain ⟨_, _, h₁, h⟩ := reader_cons h
  obtain ⟨_, _, h₂, h⟩ := reader_cons h
  obtain ⟨_, _, h₃, h⟩ := reader_cons h
  obtain ⟨_, _, h₄, _⟩ := reader_cons h
  rw [Json.hex4, h₁, h₂, h₃, h₄]
  simp only [reader_hex_digit, ha, hd, he, hf]
  exact ⟨trivial, rfl⟩

private theorem reader_hex_sound {b : ByteArray} {i n c : Nat} (h : Json.hex4 b n i = some c) :
    ∃ u, Hex4 u c ∧ slice ⟨b,i,n⟩ = u ++ slice ⟨b,i+4,n⟩ := by
  have step {j v : Nat} (hv : hexVal (Json.byteAt b n j) = some v) :=
    (reader_nonzero (b := b) (i := j) (n := n) (by intro e; rw [e] at hv; contradiction)).2
  simp only [Json.hex4, reader_hex_digit] at h
  split at h
  · rename_i w x y z hw hx hy hz
    refine ⟨[_,_,_,_], ⟨_,_,_,_,w,x,y,z,rfl,hw,hx,hy,hz,(Option.some.inj h).symm⟩, ?_⟩
    rw [step hw, step hx, step hy, step hz]
    rfl
  · contradiction

private theorem reader_eq_byte {b : ByteArray} {i n : Nat} {a : UInt8}
    (h : Json.byteAt b n i = a) (ha : a ≠ 0) :
    slice ⟨b,i,n⟩ = a :: slice ⟨b,i+1,n⟩ := by
  rw [(reader_nonzero (b := b) (i := i) (n := n) (by rw [h]; exact ha)).2, h]

private theorem reader_unit {b : ByteArray} {i n c : Nat} {s : Bool} {u t r : List UInt8}
    (h : slice ⟨b,i,n⟩ = (92 :: 117 :: u) ++ (t ++ 34 :: r)) (hu : Hex4 u c)
    (hn : ¬ PairSplit (92 :: 117 :: u) t) :
    Json.strStep b s n i = .char c (i+(92 :: 117 :: u).length) := by
  obtain ⟨hi, _, ha, h⟩ := reader_cons h
  obtain ⟨_, _, hx, h⟩ := reader_cons h
  obtain ⟨he, hl⟩ := reader_hex h hu
  have ht := reader_rest h
  rw [hl] at ht
  change slice ⟨b,i+6,n⟩ = _ at ht
  rw [Json.strStep, ite_eq_left hi, ha]
  simp only [hx, show (92 : UInt8) ≠ 34 by decide, ↓reduceIte, List.length_cons, hl]
  rw [he]
  dsimp only
  split
  · rename_i hc
    split
    · rename_i w ew
      split
      · rename_i hw
        obtain ⟨hc₁, hc₂, h₆, h₇⟩ := hc
        obtain ⟨v, hv, ev⟩ := reader_hex_sound ew
        rw [reader_eq_byte h₆ (by decide), reader_eq_byte h₇ (by decide), ev] at ht
        have noQuote : (34 : UInt8) ∉ 92 :: 117 :: v := by
          have neq {a : UInt8} {d} (hd : hexVal a = some d) : (34 : UInt8) ≠ a := by
            intro eq; rw [← eq] at hd; contradiction
          obtain ⟨_,_,_,_,_,_,_,_,rfl,h₁,h₂,h₃,h₄,_⟩ := hv
          simp [neq h₁, neq h₂, neq h₃, neq h₄]
        have ez : t ++ 34 :: r = (92 :: 117 :: v) ++ slice ⟨b,i+8+4,n⟩ := ht.symm
        apply False.elim
        apply hn
        rcases List.append_eq_append_iff.mp ez with ⟨z,hz,her⟩ | ⟨z,hz,_⟩
        · cases z with
          | nil => exact ⟨u,v,c,w,[],rfl,hu,hc₁,hc₂,by simpa using hz.symm,hv,hw⟩
          | cons a z =>
            exact (noQuote (by rw [hz, (List.cons.inj her).1]; simp)).elim
        · exact ⟨u,v,c,w,z,rfl,hu,hc₁,hc₂,hz,hv,hw⟩
      · rfl
    · rfl
  · rfl

private theorem reader_piece {b : ByteArray} {i n c : Nat} {s : Bool} {p t r : List UInt8}
    (hp : Piece p c) (hn : ¬ PairSplit p t)
    (h : slice ⟨b,i,n⟩ = p ++ (t ++ 34 :: r)) (hs : s = true → NoSurrogateBytes (slice ⟨b,i,n⟩)) :
    Json.strStep b s n i = .char c (i+p.length) := by
  cases hp
  case raw hc hl hq hb => exact reader_raw hc hl hq hb h hs
  case unit hu => exact reader_unit h hu hn
  case pair u v x y hu hv hx₁ hx₂ hy₁ hy₂ =>
    rw [List.append_assoc] at h
    obtain ⟨hi, _, ha, h⟩ := reader_cons h
    obtain ⟨_, _, hx, h⟩ := reader_cons h
    obtain ⟨he, hl⟩ := reader_hex h hu
    have ht := reader_rest h
    rw [hl] at ht
    obtain ⟨_, _, h₆, ht⟩ := reader_cons ht
    obtain ⟨_, _, h₇, ht⟩ := reader_cons ht
    obtain ⟨he', hl'⟩ := reader_hex ht hv
    rw [Json.strStep, ite_eq_left hi, ha]
    simp only [hx, show (92 : UInt8) ≠ 34 by decide, ↓reduceIte, List.length_append,
      List.length_cons, hl, hl']
    rw [he]
    dsimp only
    rw [ite_eq_left ⟨hx₁,hx₂,h₆,h₇⟩, he']
    exact ite_eq_left ⟨hy₁,hy₂⟩
  all_goals
    obtain ⟨hi, _, ha, h⟩ := reader_cons h
    obtain ⟨_, _, hx, _⟩ := reader_cons h
    rw [Json.strStep, ite_eq_left hi, ha, hx]
    rfl

private theorem reader_piece_pos {p : List UInt8} {c} (hp : Piece p c) : 0 < p.length := by
  cases hp
  case raw => unfold utf8; (repeat' split) <;> simp
  all_goals simp

private theorem reader_str {b : ByteArray} {i n : Nat} {s : Bool} {k r : List UInt8} {cs}
    (hk : StrLit k cs) (h : slice ⟨b,i,n⟩ = k ++ r)
    (hs : s = true → NoSurrogateBytes (slice ⟨b,i,n⟩)) :
    Json.byteAt b n i = 34 ∧ Json.strEnd b s n (n+1) (i+1) = some (i+k.length) := by
  have hl := reader_bound h
  obtain ⟨t,rfl,ht⟩ := hk
  rw [List.append_assoc] at h
  obtain ⟨_, _, ha, h⟩ := reader_cons h
  have aux {j fuel : Nat} {u : List UInt8} {xs} (hu : Chars u xs)
      (hj : i ≤ j) (hf : u.length < fuel) (e : slice ⟨b,j,n⟩ = u ++ 34 :: r) :
      Json.strEnd b s n fuel j = some (j+u.length+1) := by
    induction hu generalizing j fuel with
    | nil =>
      obtain ⟨hi, _, ha, _⟩ := reader_cons e
      cases fuel with
      | zero => omega
      | succ => rw [Json.strEnd, Json.strStep, ite_eq_left hi, ha]; rfl
    | cons p t c cs hp _ hn ih =>
      rw [List.append_assoc] at e
      rw [List.length_append] at hf ⊢
      have hpos := reader_piece_pos hp
      cases fuel with
      | zero => omega
      | succ f =>
        rw [Json.strEnd, reader_piece hp hn e (reader_safe_tail hs hj)]
        dsimp only
        rw [ih (by omega) (by omega) (reader_rest e), Nat.add_assoc j]
  refine ⟨ha, ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢
  rw [aux ht (by omega) (by omega) h]
  congr 1; omega

private theorem reader_digits {b : ByteArray} {i n : Nat} {t r : List UInt8}
    (hd : ∀ a ∈ t, isDigit a = true) (hr : isDigit (r.headD 0) = false)
    (h : slice ⟨b,i,n⟩ = t ++ r) :
    Json.digitsEnd b n (n+1) i 0 = (i+t.length, t.length) := by
  have aux (f m : Nat) (hf : t.length < f) :
      Json.digitsEnd b n f i m = (i+t.length, m+t.length) := by
    induction t generalizing f i m with
    | nil =>
      cases f with
      | zero => omega
      | succ =>
        rw [Json.digitsEnd, reader_byte h]
        change (if isDigit (r.headD 0) then _ else _) = _
        rw [hr]; rfl
    | cons a t ih =>
      obtain ⟨ha, ht⟩ := List.forall_mem_cons.mp hd
      obtain ⟨_, _, he, h⟩ := reader_cons h
      cases f with
      | zero => omega
      | succ =>
        rw [Json.digitsEnd, he, ite_eq_left (show Json.isDigit a = true from ha),
          ih ht h _ _ (by simp at hf; omega)]
        simp only [List.length_cons, Prod.mk.injEq]; omega
  have hb := reader_bound h
  simpa using aux (n+1) 0 (by omega)

-- The suffix starts with whitespace or a delimiter, or is empty.  Thus
-- each greedy digit run stops at exactly the grammar boundary.
private theorem reader_num {b : ByteArray} {i n : Nat} {t r : List UInt8}
    (hn : NumOk t) (hr : r.headD 0 ∈ [0,32,9,10,13,44,93,125])
    (h : slice ⟨b,i,n⟩ = t ++ r) : Json.numEnd b n i = some (i+t.length) := by
  obtain ⟨ds, f, x, ⟨sg, fp, ep, rfl, hs, hd, hf, hx⟩, hok⟩ := hn
  have hr' : isDigit (r.headD 0) = false ∧ r.headD 0 ≠ 46 ∧ r.headD 0 ≠ 101 ∧ r.headD 0 ≠ 69 := by
    generalize r.headD 0 = a at hr ⊢
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have he : isDigit ((ep ++ r).headD 0) = false ∧ (ep ++ r).headD 0 ≠ 46 := by
    rcases hx with ⟨rfl,_⟩ | ⟨e,_,_,rfl,he,_⟩
    · exact ⟨hr'.1,hr'.2.1⟩
    · rcases he with rfl|rfl <;> exact ⟨rfl, by simp [List.headD]⟩
  have hf' : isDigit ((fp ++ (ep ++ r)).headD 0) = false := by
    rcases hf with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact he.1
    · rfl
  simp only [List.append_assoc] at h
  let j := i + sg.length
  let k := j + ds.length
  let l := k + fp.length
  have sign : (if Json.byteAt b n i = 45 then i+1 else i) = j := by
    unfold j
    rcases hs with rfl | rfl
    · rw [reader_byte h]
      rcases hd with rfl | ⟨d,ds,rfl,hd,_⟩
      · rfl
      · change (if d = 45 then _ else _) = _
        rw [ite_eq_right (by rintro rfl; contradiction)]
        rfl
    · rw [reader_byte h]; rfl
  have intPart :
      (if Json.byteAt b n j = 48 then some (j+1,1)
       else if 49 ≤ Json.byteAt b n j ∧ Json.byteAt b n j ≤ 57
       then some (Json.digitsEnd b n (n+1) j 0) else none) = some (k,ds.length) := by
    have hj : slice ⟨b,j,n⟩ = ds ++ (fp ++ (ep ++ r)) := reader_rest h
    unfold k
    rcases hd with rfl | ⟨d,t,rfl,hd,hu,ht⟩
    · rw [reader_byte hj]; rfl
    · have ha : isDigit d = true := by
        simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨UInt8.le_trans (by decide : (48:UInt8) ≤ 49) hd, hu⟩
      rw [(reader_cons hj).2.2.1, ite_eq_right (by rintro rfl; contradiction), ite_eq_left ⟨hd,hu⟩,
        reader_digits (List.forall_mem_cons.mpr ⟨ha,ht⟩) hf' hj]
  have hk : slice ⟨b,k,n⟩ = fp ++ (ep ++ r) := reader_rest (reader_rest h)
  have fracPart :
      (if Json.byteAt b n k = 46 then
        match Json.digitsEnd b n (n+1) (k+1) 0 with
        | (q,m) => if m = 0 then none else some (q,true)
       else some (k,false)) = some (l,decide (f ≠ [])) := by
    unfold l
    rcases hf with ⟨rfl,rfl⟩ | ⟨rfl,hne,hf⟩
    · rw [reader_byte hk, List.nil_append, ite_eq_right he.2]; rfl
    · obtain ⟨_,_,ha,hk⟩ := reader_cons hk
      rw [ha, ite_eq_left rfl, reader_digits hf he.1 hk]
      simp [hne, Nat.add_assoc, Nat.add_comm 1]
  have expPart :
      (if Json.byteAt b n l = 101 ∨ Json.byteAt b n l = 69 then
        match Json.digitsEnd b n (n+1)
            (if Json.byteAt b n (l+1) = 43 ∨ Json.byteAt b n (l+1) = 45 then l+2 else l+1) 0 with
        | (q,m) => if m = 0 then none else some (q,true)
       else some (l,false)) = some (l+ep.length,x.isSome) := by
    have hl : slice ⟨b,l,n⟩ = ep ++ r := reader_rest hk
    rcases hx with ⟨rfl,rfl⟩ | ⟨e,sg',z,rfl,he',⟨hne,hz⟩,hsg⟩
    · rw [reader_byte hl, List.nil_append, ite_eq_right (not_or.mpr hr'.2.2)]; rfl
    · rw [List.append_assoc] at hl
      obtain ⟨_,_,ha,hl⟩ := reader_cons hl
      have hx : (if Json.byteAt b n (l+1) = 43 ∨ Json.byteAt b n (l+1) = 45 then l+2 else l+1)
          = l+1+sg'.length := by
        rw [reader_byte hl]
        rcases hsg with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
        · cases z with
          | nil => contradiction
          | cons a z =>
            have ha := hz a (by simp)
            change (if a = 43 ∨ a = 45 then _ else _) = _
            rw [ite_eq_right (by rintro (rfl|rfl) <;> contradiction)]
            rfl
        · rfl
        · rfl
      rw [ha, ite_eq_left he', hx, reader_digits hz hr'.1 (reader_rest hl)]
      have hx' : x.isSome = true := by rcases hsg with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl
      simp [hne, hx', Nat.add_assoc, Nat.add_comm 1]
  have ok : Json.numberAccepted ds.length (decide (f ≠ [])) x.isSome = true := by
    by_cases hnf : f = []
    · cases x with
      | none => simp [Json.numberAccepted, Json.maxIntDigits, hok hnf rfl]
      | some => simp [Json.numberAccepted]
    · simp [Json.numberAccepted, hnf]
  unfold Json.numEnd
  dsimp only
  rw [sign, intPart]
  dsimp only
  rw [fracPart]
  dsimp only
  rw [expPart]
  simp only [ok, ↓reduceIte, l,k,j,List.length_append,Nat.add_assoc]

private theorem reader_separator {w : List UInt8} (hw : Ws w) {a : UInt8} {t : List UInt8}
    (ha : a ∈ [44,93,125]) : (w ++ a :: t).headD 0 ∈ [0,32,9,10,13,44,93,125] := by
  cases w with
  | nil =>
    simp at ha
    rcases ha with rfl|rfl|rfl <;> simp
  | cons c w =>
    have hc := hw c (by simp)
    simp [List.headD,isWs] at hc ⊢
    rcases hc with ((rfl|rfl)|rfl)|rfl <;> simp

private theorem reader_ws_run {b : ByteArray} {i n f : Nat} {w r : List UInt8}
    (hw : Ws w) (h : slice ⟨b,i,n⟩ = w ++ r) (hf : n-i < f)
    (s : Bool) (lim dep : Nat) (a : Bool) (st : List Bool) (m : Json.Mode) :
    ∃ g, n-(i+w.length) < g ∧ Json.valueEnd b s lim n f i dep (a::st) m =
      Json.valueEnd b s lim n g (i+w.length) dep (a::st) m := by
  induction w generalizing i f with
  | nil => exact ⟨f,hf,rfl⟩
  | cons c w ih =>
    obtain ⟨hi, _, hc, ht⟩ := reader_cons h
    obtain ⟨ha, hw⟩ := List.forall_mem_cons.mp hw
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨g,hg,he⟩ := ih hw ht (f := f) (by omega)
      rw [List.length_cons, show i+(w.length+1) = i+1+w.length by omega]
      refine ⟨g,hg,?_⟩
      cases m <;> rw [Json.valueEnd.eq_def] <;>
        simp only [hi, hc, show Json.isWs c = true from ha, ↓reduceIte, he]

private theorem reader_key_run {b : ByteArray} {i n f : Nat} {w k u r : List UInt8} {cs}
    {s : Bool} (hw : Ws w) (hk : StrLit k cs) (hu : Ws u)
    (h : slice ⟨b,i,n⟩ = w ++ (k ++ (u ++ 58 :: r))) (hf : n-i < f)
    (hs : s = true → NoSurrogateBytes (slice ⟨b,i,n⟩))
    (lim dep : Nat) (st : List Bool) (ok : Bool) :
    ∃ g j, i ≤ j ∧ j = i+w.length+k.length+u.length+1 ∧ n-j < g ∧ slice ⟨b,j,n⟩ = r ∧
      Json.valueEnd b s lim n f i dep (true::st) (.key ok) =
      Json.valueEnd b s lim n g j dep (true::st) (.value false) := by
  obtain ⟨g,hg,e⟩ := reader_ws_run hw h hf s lim dep true st (.key ok)
  have h₁ := reader_rest h
  have h₂ := reader_rest h₁
  obtain ⟨ha,he⟩ := reader_str hk h₁ (reader_safe_tail hs (by omega))
  have hl : 0 < k.length := by obtain ⟨_,rfl,_⟩ := hk; simp
  have hb := reader_bound h₁
  cases g with
  | zero => omega
  | succ g =>
    obtain ⟨q,hq,e'⟩ := reader_ws_run hu h₂ (f := g) (by omega) s lim dep true st .colon
    obtain ⟨hi,_,hc,ht⟩ := reader_cons (reader_rest h₂)
    cases q with
    | zero => omega
    | succ q =>
      refine ⟨q,_,by omega,rfl,by omega,ht,?_⟩
      rw [e, Json.valueEnd.eq_def]
      dsimp only
      rw [ite_eq_left (by omega), ha]
      simp only [show Json.isWs 34 = false by rfl, Bool.false_eq_true, ↓reduceIte, he, e']
      rw [Json.valueEnd.eq_def]
      dsimp only
      rw [ite_eq_left hi, hc]; rfl

private theorem reader_scalar_run {b : ByteArray} {i n f j : Nat} {s : Bool}
    (hf : n-i < f) (hi : i < n) (hj : i < j) (lim dep : Nat) (st : List Bool) (ok : Bool)
    (ha : isWs (Json.byteAt b n i) = false ∧ Json.byteAt b n i ≠ 123 ∧
      Json.byteAt b n i ≠ 91 ∧ Json.byteAt b n i ≠ 93)
    (he : Json.scalarEnd b s n i (Json.byteAt b n i) = some j) :
    ∃ g, n-j < g ∧ Json.valueEnd b s lim n f i dep st (.value ok) =
      Json.valueEnd b s lim n g j dep st .after := by
  cases f with
  | zero => omega
  | succ f =>
    refine ⟨f,by omega,?_⟩
    rw [Json.valueEnd.eq_def]
    dsimp only
    rw [ite_eq_left hi, ite_eq_right (by rw [show Json.isWs _ = false from ha.1]; decide),
      ite_eq_right ha.2.1, ite_eq_right ha.2.2.1, ite_eq_right ha.2.2.2, he]

-- Executing a derivation leaves the enclosing stack intact.  The second
-- depth alternative is for skipValue, whose limit is the slice's stop.
private theorem reader_complete {b : ByteArray} {s : Bool} {lim n d : Nat} {t : List UInt8} {v}
    (hv : Value d t v) {i f dep : Nat} {st : List Bool} {ok : Bool} {r : List UInt8}
    (h : slice ⟨b,i,n⟩ = t ++ r) (hr : r.headD 0 ∈ [0,32,9,10,13,44,93,125])
    (hs : s = true → NoSurrogateBytes (slice ⟨b,i,n⟩)) (hf : n-i < f)
    (hd : dep+d ≤ lim ∨ n ≤ lim ∧ dep ≤ i) :
    ∃ g, n-(i+t.length) < g ∧ Json.valueEnd b s lim n f i dep st (.value ok) =
      Json.valueEnd b s lim n g (i+t.length) dep st .after := by
  induction hv using Value.rec
    (motive_2 := fun d t _ _ => ∀ {i f dep : Nat} {st : List Bool} {ok : Bool} {r : List UInt8},
      slice ⟨b,i,n⟩ = t ++ 93 :: r → (s = true → NoSurrogateBytes (slice ⟨b,i,n⟩)) → n-i < f →
      (dep+1+d ≤ lim ∨ n ≤ lim ∧ dep+1 ≤ i) →
      ∃ g, n-(i+t.length+1) < g ∧ Json.valueEnd b s lim n f i (dep+1) (false::st) (.value ok) =
        Json.valueEnd b s lim n g (i+t.length+1) dep st .after)
    (motive_3 := fun d t _ _ => ∀ {i f dep : Nat} {st : List Bool} {ok : Bool} {r : List UInt8},
      slice ⟨b,i,n⟩ = t ++ 125 :: r → (s = true → NoSurrogateBytes (slice ⟨b,i,n⟩)) → n-i < f →
      (dep+1+d ≤ lim ∨ n ≤ lim ∧ dep+1 ≤ i) →
      ∃ g, n-(i+t.length+1) < g ∧ Json.valueEnd b s lim n f i (dep+1) (true::st) (.key ok) =
        Json.valueEnd b s lim n g (i+t.length+1) dep st .after)
    generalizing i f dep st ok r
  case null | tru | fls =>
    obtain ⟨hi,_,ha,h⟩ := reader_cons h
    obtain ⟨_,_,ha₁,h⟩ := reader_cons h
    obtain ⟨_,_,ha₂,h⟩ := reader_cons h
    obtain ⟨_,_,ha₃,h⟩ := reader_cons h
    try obtain ⟨_,_,ha₄,_⟩ := reader_cons h
    apply reader_scalar_run hf hi (by exact Nat.lt_add_of_pos_right (by decide))
    · rw [ha]; decide
    · rw [ha,Json.scalarEnd, Json.literalEnd,ha,ha₁,ha₂,ha₃]
      try rw [ha₄]
      rfl
  case num hn =>
    obtain ⟨a,u,rfl,ha⟩ := reader_num_head hn
    obtain ⟨hi,_,he,_⟩ := reader_cons h
    apply reader_scalar_run hf hi (by simp)
    · rw [he]
      simp [isWs,isDigit,UInt8.le_iff_toNat_le,← UInt8.toNat_inj,UInt8.toNat_ofNat] at ha ⊢
      omega
    · rw [he,Json.scalarEnd,ite_eq_right (by rintro rfl; contradiction),
        ite_eq_left (show a = 45 ∨ Json.isDigit a = true from ha)]
      exact reader_num hn hr h
  case str hk =>
    obtain ⟨ha,he⟩ := reader_str hk h hs
    have hi := (reader_nonzero (b := b) (i := i) (n := n) (by rw [ha]; decide)).1
    apply reader_scalar_run hf hi (by obtain ⟨_,rfl,_⟩ := hk; simp)
    · rw [ha]; decide
    · rw [ha, Json.scalarEnd, ite_eq_left rfl]; exact he
  case arr t xs _ ih | obj t xs _ ih =>
    rw [List.append_assoc] at h
    obtain ⟨hi,_,ha,ht⟩ := reader_cons h
    have hd' : dep < lim := by omega
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨g,hg,he⟩ := ih (dep := dep) (st := st) (ok := true) (f := f)
        ht (reader_safe_tail hs (by omega)) (by omega) (by omega)
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [show i+(t.length+1+1) = i+1+t.length+1 by omega]
      refine ⟨g,hg,?_⟩
      rw [Json.valueEnd.eq_def]
      dsimp only
      rw [ite_eq_left hi, ha]
      simp +decide only [hd', ↓reduceIte]
      exact he
  case emptyArr w hw | emptyObj w hw =>
    rw [List.append_assoc] at h
    obtain ⟨hi,_,ha,ht⟩ := reader_cons h
    have hd' : dep < lim := by omega
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨hc,_,he,_⟩ := reader_cons (reader_rest ht)
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [show i+(w.length+1+1) = i+1+w.length+1 by omega]
      rw [Json.valueEnd.eq_def]
      dsimp only
      rw [ite_eq_left hi, ha]
      simp +decide only [hd', ↓reduceIte]
      first
      | obtain ⟨g,hg,eg⟩ := reader_ws_run hw ht (f := f) (by omega) s lim (dep+1) false st (.value true)
        rw [eg]
      | obtain ⟨g,hg,eg⟩ := reader_ws_run hw ht (f := f) (by omega) s lim (dep+1) true st (.key true)
        rw [eg]
      cases g with
      | zero => omega
      | succ g =>
        refine ⟨g,by omega,?_⟩
        rw [Json.valueEnd.eq_def]
        dsimp only
        rw [ite_eq_left hc, he]; rfl
  case one hw _ hu ih i f dep st ok r h hs hf hd |
      cons hw _ hu _ ih tail i f dep st ok r h hs hf hd =>
    simp only [List.append_assoc, List.cons_append] at h
    obtain ⟨g,hg,eg⟩ := reader_ws_run hw h hf s lim (dep+1) false st (.value ok)
    have hv := reader_rest h
    obtain ⟨q,hq,eq⟩ := ih (st := false::st) (ok := ok) (f := g) (dep := dep+1)
      hv (reader_separator hu (by simp)) (reader_safe_tail hs (by omega)) hg (by omega)
    obtain ⟨z,hz,ez⟩ := reader_ws_run hu (reader_rest hv) hq s lim (dep+1) false st .after
    obtain ⟨hi,_,hc,ht⟩ := reader_cons (reader_rest (reader_rest hv))
    rw [eg,eq,ez]
    cases z with
    | zero => omega
    | succ z =>
      rw [Json.valueEnd.eq_def]
      dsimp only
      rw [ite_eq_left hi, hc]
      simp only [List.length_append, List.length_cons]
      first
      | obtain ⟨g,hg,he⟩ := tail (f := z) (dep := dep) (st := st) (ok := false)
          ht (reader_safe_tail hs (by omega)) (by omega) (by omega)
        refine ⟨g,by omega,?_⟩
        simp +decide only [↓reduceIte]
        rw [he]
        congr 1; omega
      | refine ⟨z,by omega,?_⟩
        simp +decide only [↓reduceIte,Nat.add_sub_cancel]
        congr 1; omega
  case' one ha hk hb hw _ hu ih i f dep => intro st ok r h hs hf hd
  case' cons ha hk hb hw _ hu _ ih tail i f dep => intro st ok r h hs hf hd
  case one | cons =>
    simp only [List.append_assoc, List.cons_append] at h
    obtain ⟨f',j,hj,ej,hf',h',e'⟩ := reader_key_run ha hk hb h hf hs lim (dep+1) st ok
    rw [e']
    obtain ⟨g,hg,eg⟩ := reader_ws_run hw h' hf' s lim (dep+1) true st (.value false)
    have hv := reader_rest h'
    obtain ⟨q,hq,eq⟩ := ih (st := true::st) (ok := false) (f := g) (dep := dep+1)
      hv (reader_separator hu (by simp)) (reader_safe_tail hs (by omega)) hg (by omega)
    obtain ⟨z,hz,ez⟩ := reader_ws_run hu (reader_rest hv) hq s lim (dep+1) true st .after
    obtain ⟨hi,_,hc,ht⟩ := reader_cons (reader_rest (reader_rest hv))
    rw [eg,eq,ez]
    cases z with
    | zero => omega
    | succ z =>
      rw [Json.valueEnd.eq_def]
      dsimp only
      rw [ite_eq_left hi, hc]
      simp only [List.length_append, List.length_cons]
      first
      | obtain ⟨g,hg,he⟩ := tail (f := z) (dep := dep) (st := st) (ok := false)
          ht (reader_safe_tail hs (by omega)) (by omega) (by omega)
        refine ⟨g,by omega,?_⟩
        simp +decide only [↓reduceIte]
        rw [he]
        congr 1; omega
      | refine ⟨z,by omega,?_⟩
        simp +decide only [↓reduceIte,Nat.add_sub_cancel]
        congr 1; omega

private theorem reader_skip {b : ByteArray} {i n : Nat} {w r : List UInt8}
    (hw : Ws w) (h : slice ⟨b,i,n⟩ = w ++ r) (hr : isWs (r.headD 0) = false) :
    Json.skipWs b n (n+1) i = i+w.length := by
  suffices ∀ f, w.length < f → Json.skipWs b n f i = i+w.length from
    this _ (by have := reader_bound h; omega)
  intro f hf
  induction w generalizing i f with
  | nil =>
    cases f with
    | zero => omega
    | succ =>
      rw [Json.skipWs, reader_byte h, ite_eq_right (by change ¬ isWs (r.headD 0) = true; rw [hr]; decide)]
      rfl
  | cons c w ih =>
    obtain ⟨_,_,ha,h⟩ := reader_cons h
    obtain ⟨hc,hw⟩ := List.forall_mem_cons.mp hw
    cases f with
    | zero => omega
    | succ =>
      rw [Json.skipWs, ha, ite_eq_left (show Json.isWs c = true from hc), ih hw h _ (by simp at hf; omega),
        List.length_cons]
      omega

private theorem reader_value {b : ByteArray} {s : Bool} {lim n d i : Nat} {t r : List UInt8} {v}
    (hv : Value d t v) (h : slice ⟨b,i,n⟩ = t ++ r) (hr : r.headD 0 ∈ [0,32,9,10,13,44,93,125])
    (hs : s = true → NoSurrogateBytes (slice ⟨b,i,n⟩)) (hd : d ≤ lim ∨ n ≤ lim) :
    Json.valueEnd b s lim n (n+1) i 0 [] (.value false) = some (i+t.length) := by
  obtain ⟨g,hg,he⟩ := reader_complete (lim := lim) (dep := 0) (st := []) (ok := false) (f := n+1)
    hv h hr hs (by omega) (by omega)
  cases g with
  | zero => omega
  | succ => rw [he, Json.valueEnd.eq_2]

-- In the reverse direction, reconstruct a code point from the accepted
-- bytes and check that encoding it produces those same bytes.
private theorem reader_utf2 {a x : UInt8} (ha : 194 ≤ a ∧ a ≤ 223) (hx : Json.isCont x = true) :
    ∃ c, Piece [a,x] c := by
  let c := (a.toNat - 192)*64 + (x.toNat - 128)
  simp only [Json.isCont, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
    UInt8.toNat_ofNat] at ha hx
  have he : utf8 c = [a,x] := by
    unfold utf8 c
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    simp only [List.cons.injEq, and_true, ← UInt8.toNat_inj, Nat.toUInt8_eq, UInt8.toNat_ofNat']
    omega
  exact ⟨c, he ▸ Piece.raw c (by unfold CodePoint c; omega) (by unfold c; omega)
    (by unfold c; omega) (by unfold c; omega)⟩

private theorem reader_utf3 {a x y : UInt8} {s : Bool} (ha : 224 ≤ a ∧ a ≤ 239)
    (hx : (if a = 224 then 160 else 128) ≤ x ∧ x ≤ (if a = 237 ∧ s = true then 159 else 191) ∧
      Json.isCont y = true) :
    (∃ c, Piece [a,x,y] c) ∧ (a = 237 → s = true → x < 160) := by
  let c := (a.toNat - 224)*4096 + (x.toNat - 128)*64 + (y.toNat - 128)
  constructor
  · have hx' : 128 ≤ x.toNat ∧ x.toNat ≤ 191 ∧ (a.toNat = 224 → 160 ≤ x.toNat) := by
      simp only [Json.isCont, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
        apply_ite UInt8.toNat, ← UInt8.toNat_inj, UInt8.toNat_ofNat] at hx
      (repeat' split at hx) <;> omega
    have hy := hx.2.2
    simp only [Json.isCont, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
      UInt8.toNat_ofNat] at ha hy
    have he : utf8 c = [a,x,y] := by
      unfold utf8 c
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [List.cons.injEq, and_true, ← UInt8.toNat_inj, Nat.toUInt8_eq, UInt8.toNat_ofNat']
      omega
    exact ⟨c, he ▸ Piece.raw c (by unfold CodePoint c; omega) (by unfold c; omega)
      (by unfold c; omega) (by unfold c; omega)⟩
  · intro he hs
    have h := hx.2.1
    rw [ite_eq_left ⟨he,hs⟩] at h
    exact UInt8.lt_of_le_of_lt h (by decide)

private theorem reader_utf4 {a x y z : UInt8} (ha : 240 ≤ a ∧ a ≤ 244)
    (hx : (if a = 240 then 144 else 128) ≤ x ∧ x ≤ (if a = 244 then 143 else 191) ∧
      Json.isCont y = true ∧ Json.isCont z = true) : ∃ c, Piece [a,x,y,z] c := by
  let c := (a.toNat - 240)*262144 + (x.toNat - 128)*4096 + (y.toNat - 128)*64 + (z.toNat - 128)
  have hx' : 128 ≤ x.toNat ∧ x.toNat ≤ 191 ∧ (a.toNat = 240 → 144 ≤ x.toNat) ∧
      (a.toNat = 244 → x.toNat ≤ 143) := by
    simp only [UInt8.le_iff_toNat_le, apply_ite UInt8.toNat, ← UInt8.toNat_inj, UInt8.toNat_ofNat] at hx
    (repeat' split at hx) <;> omega
  have hy := hx.2.2
  simp only [Json.isCont, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
    UInt8.toNat_ofNat] at ha hy
  have he : utf8 c = [a,x,y,z] := by
    unfold utf8 c
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [List.cons.injEq, and_true, ← UInt8.toNat_inj, Nat.toUInt8_eq, UInt8.toNat_ofNat']
    omega
  exact ⟨c, he ▸ Piece.raw c (by unfold CodePoint c; omega) (by unfold c; omega)
    (by unfold c; omega) (by unfold c; omega)⟩

private theorem reader_safe_append {t r : List UInt8} (ht : (237 : UInt8) ∉ t)
    (hr : NoSurrogateBytes r) : NoSurrogateBytes (t ++ r) := by
  induction t with
  | nil => exact hr
  | cons a t ih =>
    simp only [List.mem_cons, not_or] at ht
    exact reader_safe_cons (Ne.symm ht.1) (ih ht.2)

private theorem reader_utf_sound {b : ByteArray} {i n j v : Nat} {s : Bool}
    (h : Json.utf8At b s n i (Json.byteAt b n i) = .char v j) :
    ∃ p c, Piece p c ∧ j = i+p.length ∧ slice ⟨b,i,n⟩ = p ++ slice ⟨b,j,n⟩ ∧
      (s = true → NoSurrogateBytes (slice ⟨b,j,n⟩) → NoSurrogateBytes (slice ⟨b,i,n⟩)) := by
  have cont {a} (ha : Json.isCont a = true) : a ≠ 0 ∧ (237 : UInt8) ≠ a := by
    constructor <;> rintro rfl <;> contradiction
  unfold Json.utf8At at h
  dsimp only at h
  split at h
  · rename_i ha
    split at h
    · rename_i hx
      obtain ⟨c,hp⟩ := reader_utf2 ha hx
      obtain ⟨_,rfl⟩ := Json.Chr.char.inj h
      have hn : Json.byteAt b n i ≠ 0 := by intro e; rw [e] at ha; contradiction
      have he := (reader_nonzero hn).2
      rw [(reader_nonzero (cont hx).1).2] at he
      refine ⟨_,c,hp,rfl,he,?_⟩
      intro _ hr
      rw [he]
      apply reader_safe_cons _ (reader_safe_cons (Ne.symm (cont hx).2) hr)
      intro e; rw [e] at ha; contradiction
    · contradiction
  split at h
  · rename_i ha
    by_cases hx : (if Json.byteAt b n i = 224 then 160 else 128) ≤ Json.byteAt b n (i+1) ∧
        Json.byteAt b n (i+1) ≤ (if Json.byteAt b n i = 237 ∧ s = true then 159 else 191) ∧
        Json.isCont (Json.byteAt b n (i+2)) = true
    · rw [ite_eq_left hx] at h
      obtain ⟨⟨c,hp⟩,hs⟩ := reader_utf3 ha hx
      obtain ⟨_,rfl⟩ := Json.Chr.char.inj h
      have hn : Json.byteAt b n i ≠ 0 := by intro e; rw [e] at ha; contradiction
      have hn' : Json.byteAt b n (i+1) ≠ 0 := by
        have hh := hx.1
        intro e; rw [e] at hh; split at hh <;> revert hh <;> decide
      have hn'' : Json.byteAt b n (i+1) ≠ 237 := by
        have hh := hx.2.1
        intro e; rw [e] at hh; split at hh <;> revert hh <;> decide
      have he := (reader_nonzero hn).2
      rw [(reader_nonzero hn').2,(reader_nonzero (cont hx.2.2).1).2] at he
      refine ⟨_,c,hp,rfl,he,?_⟩
      intro hstr hr l x r e
      rw [he] at e
      cases l with
      | nil => rw [← (List.cons.inj (List.cons.inj e).2).1]; exact hs (List.cons.inj e).1 hstr
      | cons _ l =>
        exact reader_safe_cons hn'' (reader_safe_cons (Ne.symm (cont hx.2.2).2) hr)
          l x r (List.cons.inj e).2
    · rw [ite_eq_right hx] at h; contradiction
  split at h
  · rename_i ha
    by_cases hx : (if Json.byteAt b n i = 240 then 144 else 128) ≤ Json.byteAt b n (i+1) ∧
        Json.byteAt b n (i+1) ≤ (if Json.byteAt b n i = 244 then 143 else 191) ∧
        Json.isCont (Json.byteAt b n (i+2)) = true ∧ Json.isCont (Json.byteAt b n (i+3)) = true
    · rw [ite_eq_left hx] at h
      obtain ⟨c,hp⟩ := reader_utf4 ha hx
      obtain ⟨_,rfl⟩ := Json.Chr.char.inj h
      have hn : Json.byteAt b n i ≠ 0 := by intro e; rw [e] at ha; contradiction
      have hn' : Json.byteAt b n (i+1) ≠ 0 := by
        have hh := hx.1
        intro e; rw [e] at hh; split at hh <;> revert hh <;> decide
      have hn'' : Json.byteAt b n (i+1) ≠ 237 := by
        have hh := hx.2.1
        intro e; rw [e] at hh; split at hh <;> revert hh <;> decide
      have he := (reader_nonzero hn).2
      rw [(reader_nonzero hn').2,(reader_nonzero (cont hx.2.2.1).1).2,
        (reader_nonzero (cont hx.2.2.2).1).2] at he
      refine ⟨_,c,hp,rfl,he,?_⟩
      intro _ hr
      rw [he]
      apply reader_safe_cons _ (reader_safe_cons hn'' (reader_safe_cons (Ne.symm (cont hx.2.2.1).2)
        (reader_safe_cons (Ne.symm (cont hx.2.2.2).2) hr)))
      intro e; rw [e] at ha; contradiction
    · rw [ite_eq_right hx] at h; contradiction
  · contradiction

private theorem reader_hex_info {p : List UInt8} {c} (h : Hex4 p c) :
    p.length = 4 ∧ (237 : UInt8) ∉ p := by
  have ne {a : UInt8} {d} (h : hexVal a = some d) : (237 : UInt8) ≠ a := by
    intro e; rw [← e] at h; contradiction
  obtain ⟨_,_,_,_,_,_,_,_,rfl,ha,hb,hc,hd,_⟩ := h
  simp [ne ha,ne hb,ne hc,ne hd]

private theorem reader_escape {a : UInt8} {c} (h : Json.escapeChar a = some c) :
    Piece [92,a] c ∧ a ≠ 0 ∧ a ≠ 237 := by
  have h₀ : a ≠ 0 := by rintro rfl; contradiction
  have h₁ : a ≠ 237 := by rintro rfl; contradiction
  refine ⟨?_,h₀,h₁⟩
  unfold Json.escapeChar at h
  (repeat' split at h) <;> first | contradiction | subst a; cases h; constructor

private theorem reader_step {b : ByteArray} {i n j v : Nat} {s : Bool}
    (h : Json.strStep b s n i = .char v j) :
    ∃ p c, Piece p c ∧ j = i+p.length ∧ slice ⟨b,i,n⟩ = p ++ slice ⟨b,j,n⟩ ∧
      (s = true → NoSurrogateBytes (slice ⟨b,j,n⟩) → NoSurrogateBytes (slice ⟨b,i,n⟩)) := by
  unfold Json.strStep at h
  dsimp only at h
  split at h
  case isFalse => contradiction
  split at h
  case isTrue => contradiction
  rename_i hi hq
  split at h
  · rename_i ha
    have he := reader_eq_byte ha (by decide)
    split at h
    · rename_i hb
      rw [reader_eq_byte hb (by decide)] at he
      split at h
      · contradiction
      rename_i x hx
      obtain ⟨u,hu,eu⟩ := reader_hex_sound hx
      rw [eu] at he
      have unit (ej : i+6 = j) : ∃ p c, Piece p c ∧ j = i+p.length ∧
          slice ⟨b,i,n⟩ = p ++ slice ⟨b,j,n⟩ ∧
          (s = true → NoSurrogateBytes (slice ⟨b,j,n⟩) → NoSurrogateBytes (slice ⟨b,i,n⟩)) := by
        subst j
        refine ⟨_,_,.unit u x hu,by simp [(reader_hex_info hu).1],he,?_⟩
        intro _ hr
        rw [he]
        exact reader_safe_cons (by decide) (reader_safe_cons (by decide)
          (reader_safe_append (reader_hex_info hu).2 hr))
      split at h
      case isFalse => exact unit (Json.Chr.char.inj h).2
      rename_i hh
      split at h
      · rename_i y hy
        split at h
        · rename_i hl
          obtain ⟨v,hv,ev⟩ := reader_hex_sound hy
          obtain ⟨h₁,h₂,h₃,h₄⟩ := hh
          rw [reader_eq_byte h₃ (by decide),reader_eq_byte h₄ (by decide),ev] at he
          obtain ⟨_,rfl⟩ := Json.Chr.char.inj h
          refine ⟨_,_,.pair u v x y hu hv h₁ h₂ hl.1 hl.2,?_,?_,?_⟩
          · simp [(reader_hex_info hu).1,(reader_hex_info hv).1]
          · rw [List.append_assoc]; exact he
          · intro _ hr
            rw [he]
            exact reader_safe_cons (by decide) (reader_safe_cons (by decide)
              (reader_safe_append (reader_hex_info hu).2 (reader_safe_cons (by decide)
              (reader_safe_cons (by decide) (reader_safe_append (reader_hex_info hv).2 hr)))))
        · exact unit (Json.Chr.char.inj h).2
      · exact unit (Json.Chr.char.inj h).2
    · split at h
      · rename_i c hc
        obtain ⟨hp,hn,hn'⟩ := reader_escape hc
        rw [(reader_nonzero hn).2] at he
        obtain ⟨_,rfl⟩ := Json.Chr.char.inj h
        refine ⟨_,_,hp,rfl,he,?_⟩
        intro _ hr
        rw [he]
        exact reader_safe_cons (by decide) (reader_safe_cons hn' hr)
      · contradiction
  · rename_i hb
    split at h
    · contradiction
    rename_i hlo
    split at h
    · rename_i hu
      obtain ⟨_,rfl⟩ := Json.Chr.char.inj h
      have hn : Json.byteAt b n i ≠ 0 := by intro e; rw [e] at hlo; contradiction
      have hn' : Json.byteAt b n i ≠ 237 := by intro e; rw [e] at hu; contradiction
      have he := (reader_nonzero hn).2
      simp only [UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj, UInt8.toNat_ofNat] at hu hlo hq hb
      have hp := Piece.raw (Json.byteAt b n i).toNat (by unfold CodePoint; omega)
        (by omega) (by omega) (by omega)
      rw [utf8,ite_eq_left (by omega)] at hp
      simp at hp
      refine ⟨_,_,hp,rfl,he,?_⟩
      intro _ hr
      rw [he]
      exact reader_safe_cons hn' hr
    · exact reader_utf_sound h

-- A putative split pair would have advanced by twelve bytes, whereas the
-- first escape alone accounts for six.
private theorem reader_not_split {b : ByteArray} {i n j v : Nat} {s : Bool} {p t r : List UInt8}
    (h : Json.strStep b s n i = .char v j)
    (he : slice ⟨b,i,n⟩ = p ++ (t ++ r)) (hj : j = i+p.length) : ¬ PairSplit p t := by
  rintro ⟨u,w,x,y,z,rfl,hu,hx,hx',rfl,hw,hy,hy'⟩
  simp only [List.length_cons,(reader_hex_info hu).1] at hj
  rw [List.append_assoc _ z r] at he
  obtain ⟨hi,_,ha,he⟩ := reader_cons he
  obtain ⟨_,_,hb,he⟩ := reader_cons he
  obtain ⟨eu,hl⟩ := reader_hex he hu
  have ht := reader_rest he
  rw [hl] at ht
  obtain ⟨_,_,hc,ht⟩ := reader_cons ht
  obtain ⟨_,_,hd,ht⟩ := reader_cons ht
  have ew := (reader_hex ht hw).1
  rw [Json.strStep, ite_eq_left hi,ha] at h
  simp only [hb, show (92:UInt8) ≠ 34 by decide, ↓reduceIte] at h
  rw [eu] at h
  dsimp only at h
  rw [ite_eq_left ⟨hx,hx',hc,hd⟩,ew] at h
  dsimp only at h
  rw [ite_eq_left ⟨hy,hy'⟩] at h
  have := (Json.Chr.char.inj h).2
  omega

private theorem reader_str_sound {b : ByteArray} {i n j f : Nat} {s : Bool}
    (ha : Json.byteAt b n i = 34) (h : Json.strEnd b s n f (i+1) = some j) :
    ∃ k cs, StrLit k cs ∧ j = i+k.length ∧ slice ⟨b,i,n⟩ = k ++ slice ⟨b,j,n⟩ ∧
      (s = true → NoSurrogateBytes (slice ⟨b,j,n⟩) → NoSurrogateBytes (slice ⟨b,i,n⟩)) := by
  have aux {q : Nat} (he : Json.strEnd b s n f q = some j) :
      ∃ t cs, Chars t cs ∧ j = q+t.length+1 ∧ slice ⟨b,q,n⟩ = t ++ 34 :: slice ⟨b,j,n⟩ ∧
        (s = true → NoSurrogateBytes (slice ⟨b,j,n⟩) → NoSurrogateBytes (slice ⟨b,q,n⟩)) := by
    clear h
    induction f generalizing q with
    | zero => contradiction
    | succ f ih =>
      rw [Json.strEnd] at he
      split at he
      · rename_i l hs
        obtain rfl := Option.some.inj he
        unfold Json.strStep at hs
        split at hs
        case isFalse => contradiction
        dsimp only at hs
        split at hs
        · rename_i hq
          obtain rfl := Json.Chr.close.inj hs
          have eq := reader_eq_byte hq (by decide)
          refine ⟨_,_,.nil,rfl,eq,?_⟩
          intro _ hr; rw [eq]; exact reader_safe_cons (by decide) hr
        · split at hs
          · (repeat' split at hs) <;> contradiction
          · split at hs
            · contradiction
            split at hs
            · contradiction
            unfold Json.utf8At at hs
            dsimp only at hs
            (repeat' split at hs) <;> contradiction
      · rename_i v l hs
        obtain ⟨p,c,hp,hl,ep,sp⟩ := reader_step hs
        obtain ⟨t,cs,ht,hj,et,st⟩ := ih he
        rw [et] at ep
        refine ⟨_,_,.cons p t c cs hp ht (reader_not_split hs ep hl),?_,?_,?_⟩
        · rw [List.length_append]; omega
        · rw [List.append_assoc]; exact ep
        · exact fun e hr => sp e (st e hr)
      · contradiction
  obtain ⟨t,cs,ht,hj,et,st⟩ := aux h
  have hi := reader_eq_byte ha (by decide)
  refine ⟨_,cs,⟨t,rfl,ht⟩,?_,?_,?_⟩
  · simp; omega
  · rw [hi,et,List.append_assoc]; rfl
  · intro e hr; rw [hi]; exact reader_safe_cons (by decide) (st e hr)

private theorem reader_digits_sound {b : ByteArray} {n f i m j k : Nat}
    (h : Json.digitsEnd b n f i m = (j,k)) :
    ∃ t, (∀ a ∈ t, isDigit a = true) ∧ j = i+t.length ∧ k = m+t.length ∧
      slice ⟨b,i,n⟩ = t ++ slice ⟨b,j,n⟩ := by
  induction f generalizing i m with
  | zero =>
    cases h
    exact ⟨[],by simp,rfl,rfl,rfl⟩
  | succ f ih =>
    rw [Json.digitsEnd] at h
    split at h
    · rename_i hd
      obtain ⟨t,ht,hj,hk,he⟩ := ih h
      have hn : Json.byteAt b n i ≠ 0 := by intro e; rw [e] at hd; contradiction
      refine ⟨_::t,List.forall_mem_cons.mpr ⟨hd,ht⟩,?_,?_,?_⟩
      · rw [List.length_cons]; omega
      · rw [List.length_cons]; omega
      · rw [(reader_nonzero hn).2,he]; rfl
    · cases h
      exact ⟨[],by simp,rfl,rfl,rfl⟩

private theorem reader_num_safe {t : List UInt8} (h : NumOk t) : (237 : UInt8) ∉ t := by
  obtain ⟨i,f,x,⟨s,fp,ep,rfl,hs,hi,hf,he⟩,_⟩ := h
  have digits {t : List UInt8} (ht : ∀ a ∈ t, isDigit a = true) : (237 : UInt8) ∉ t := by
    intro hh; have := ht _ hh; contradiction
  simp only [List.mem_append,not_or]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rcases hs with rfl|rfl <;> simp
  · rcases hi with rfl|⟨a,t,rfl,_,hu,ht⟩
    · simp
    · simp only [List.mem_cons,not_or]
      exact ⟨by rintro rfl; contradiction,digits ht⟩
  · rcases hf with ⟨rfl,_⟩|⟨rfl,_,ht⟩
    · simp
    · simp [digits ht]
  · rcases he with ⟨rfl,_⟩|⟨e,sg,z,rfl,he,⟨_,ht⟩,hsg⟩
    · simp
    · rcases he with rfl|rfl <;> rcases hsg with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [digits ht]

private theorem reader_num_sound {b : ByteArray} {n i j : Nat}
    (h : Json.numEnd b n i = some j) :
    ∃ t, NumOk t ∧ j = i+t.length ∧ slice ⟨b,i,n⟩ = t ++ slice ⟨b,j,n⟩ := by
  unfold Json.numEnd at h
  dsimp only at h
  generalize hs : (if Json.byteAt b n i = 45 then i+1 else i) = q at h
  have sign : ∃ s : List UInt8, (s = [] ∨ s = [45]) ∧ q = i+s.length ∧
      slice ⟨b,i,n⟩ = s ++ slice ⟨b,q,n⟩ := by
    split at hs
    · rename_i he
      subst q
      exact ⟨[45],.inr rfl,rfl,reader_eq_byte he (by decide)⟩
    · subst q; exact ⟨[],.inl rfl,rfl,rfl⟩
  obtain ⟨s,hsg,hq,es⟩ := sign
  split at h
  · contradiction
  rename_i k m hm
  have intPart : ∃ ds, IntDigits ds ∧ k = q+ds.length ∧ m = ds.length ∧
      slice ⟨b,q,n⟩ = ds ++ slice ⟨b,k,n⟩ := by
    split at hm
    · rename_i e
      cases hm
      exact ⟨[48],.inl rfl,rfl,rfl,reader_eq_byte e (by decide)⟩
    split at hm
    · rename_i ha
      have he := Option.some.inj hm
      rw [Json.digitsEnd, ite_eq_left (by
        simp only [Json.isDigit, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨UInt8.le_trans (by decide : (48:UInt8) ≤ 49) ha.1,ha.2⟩)] at he
      obtain ⟨t,ht,hk,hm',et⟩ := reader_digits_sound he
      have hn : Json.byteAt b n q ≠ 0 := by intro e; rw [e] at ha; contradiction
      refine ⟨_::t,.inr ⟨_,t,rfl,ha.1,ha.2,ht⟩,?_,?_,?_⟩
      · rw [List.length_cons]; omega
      · rw [List.length_cons]; omega
      · rw [(reader_nonzero hn).2,et]; rfl
    · contradiction
  obtain ⟨ds,hd,hk,hml,ed⟩ := intPart
  split at h
  · contradiction
  rename_i l frac hfr
  have frPart : ∃ fp f : List UInt8, (fp = [] ∧ f = [] ∨ fp = 46::f ∧ SomeDigits f) ∧
      (f = [] → frac = false) ∧ l = k+fp.length ∧ slice ⟨b,k,n⟩ = fp ++ slice ⟨b,l,n⟩ := by
    split at hfr
    · rename_i he
      generalize eg : Json.digitsEnd b n (n+1) (k+1) 0 = g at hfr
      obtain ⟨p,c⟩ := g
      obtain ⟨t,ht,hp,hc,et⟩ := reader_digits_sound eg
      dsimp only at hfr
      split at hfr
      · contradiction
      rename_i hn
      cases hfr
      have hne : t ≠ [] := by intro e; rw [e] at hc; exact hn hc
      refine ⟨46::t,t,.inr ⟨rfl,hne,ht⟩,fun e => (hne e).elim,?_,?_⟩
      · rw [List.length_cons]; omega
      · rw [reader_eq_byte he (by decide),et]; rfl
    · cases hfr
      exact ⟨[],[],.inl ⟨rfl,rfl⟩,fun _ => rfl,rfl,rfl⟩
  obtain ⟨fp,f,hf,hfrac,hl,ef⟩ := frPart
  split at h
  · contradiction
  rename_i z expo hexp
  split at h
  case isFalse => contradiction
  rename_i ho
  obtain rfl := Option.some.inj h
  have exPart : ∃ (ep : List UInt8) (x : Option Int), (ep = [] ∧ x = none ∨
      ∃ e sg ds, ep = e :: sg ++ ds ∧ (e = 101 ∨ e = 69) ∧ SomeDigits ds ∧
        (sg = [] ∧ x = some (digitsVal ds) ∨ sg = [43] ∧ x = some (digitsVal ds) ∨
          sg = [45] ∧ x = some (-(digitsVal ds : Int)))) ∧
      (x = none → expo = false) ∧ z = l+ep.length ∧ slice ⟨b,l,n⟩ = ep ++ slice ⟨b,z,n⟩ := by
    split at hexp
    · rename_i he
      generalize esg : (if Json.byteAt b n (l+1) = 43 ∨ Json.byteAt b n (l+1) = 45
        then l+2 else l+1) = a at hexp
      generalize eg : Json.digitsEnd b n (n+1) a 0 = g at hexp
      obtain ⟨p,c⟩ := g
      obtain ⟨t,ht,hp,hc,et⟩ := reader_digits_sound eg
      dsimp only at hexp
      split at hexp
      · contradiction
      rename_i hn
      cases hexp
      have hne : t ≠ [] := by intro e; rw [e] at hc; exact hn hc
      have h₀ : Json.byteAt b n l ≠ 0 := by intro e; rw [e] at he; contradiction
      have eb := (reader_nonzero h₀).2
      split at esg
      · rename_i hs'
        rcases hs' with ha|ha
        · refine ⟨_,some (digitsVal t),.inr ⟨_,[43],t,rfl,he,⟨hne,ht⟩,.inr (.inl ⟨rfl,rfl⟩)⟩,
            by simp,by simp; omega,?_⟩
          subst a
          rw [eb,reader_eq_byte ha (by decide)]
          rw [et]; rfl
        · refine ⟨_,some (-(digitsVal t : Int)),.inr ⟨_,[45],t,rfl,he,⟨hne,ht⟩,.inr (.inr ⟨rfl,rfl⟩)⟩,
            by simp,by simp; omega,?_⟩
          subst a
          rw [eb,reader_eq_byte ha (by decide),et]; rfl
      · refine ⟨_,some (digitsVal t),.inr ⟨_,[],t,rfl,he,⟨hne,ht⟩,.inl ⟨rfl,rfl⟩⟩,
          by simp,by simp; omega,?_⟩
        subst a
        rw [eb,et]; rfl
    · cases hexp
      exact ⟨[],none,.inl ⟨rfl,rfl⟩,fun _ => rfl,rfl,rfl⟩
  obtain ⟨ep,x,hx,hex,hz,ee⟩ := exPart
  refine ⟨_,⟨ds,f,x,⟨s,fp,ep,rfl,hsg,hd,hf,hx⟩,?_⟩,?_,?_⟩
  · intro hf hx
    simpa [Json.numberAccepted,Json.maxIntDigits,hfrac hf,hex hx,hml] using ho
  · simp only [List.length_append]; omega
  · rw [es,ed,ef,ee]; simp only [List.append_assoc]

private theorem reader_scalar_sound {b : ByteArray} {i n j : Nat} {s : Bool}
    (h : Json.scalarEnd b s n i (Json.byteAt b n i) = some j) (d : Nat) :
    ∃ t v, Value d t v ∧ j = i+t.length ∧ slice ⟨b,i,n⟩ = t ++ slice ⟨b,j,n⟩ ∧
      (s = true → NoSurrogateBytes (slice ⟨b,j,n⟩) → NoSurrogateBytes (slice ⟨b,i,n⟩)) := by
  unfold Json.scalarEnd at h
  split at h
  · rename_i ha
    obtain ⟨k,cs,hk,hj,e,hs⟩ := reader_str_sound ha h
    exact ⟨_,_,.str d k cs hk,hj,e,hs⟩
  split at h
  · obtain ⟨t,hn,hj,e⟩ := reader_num_sound h
    refine ⟨_,_,.num d t hn,hj,e,?_⟩
    intro _ hr; rw [e]; exact reader_safe_append (reader_num_safe hn) hr
  unfold Json.literalEnd at h
  dsimp only at h
  split at h
  · rename_i ha
    cases h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ha
    refine ⟨_,_,.tru d,rfl,?_,?_⟩ <;>
      rw [reader_eq_byte h₁ (by decide),reader_eq_byte h₂ (by decide),
        reader_eq_byte h₃ (by decide),reader_eq_byte h₄ (by decide)]
    · rfl
    · exact fun _ => reader_safe_append (t := [116,114,117,101]) (by decide)
  split at h
  · rename_i ha
    cases h
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ha
    refine ⟨_,_,.fls d,rfl,?_,?_⟩ <;>
      rw [reader_eq_byte h₁ (by decide),reader_eq_byte h₂ (by decide),
        reader_eq_byte h₃ (by decide),reader_eq_byte h₄ (by decide),reader_eq_byte h₅ (by decide)]
    · rfl
    · exact fun _ => reader_safe_append (t := [102,97,108,115,101]) (by decide)
  split at h
  · rename_i ha
    cases h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ha
    refine ⟨_,_,.null d,rfl,?_,?_⟩ <;>
      rw [reader_eq_byte h₁ (by decide),reader_eq_byte h₂ (by decide),
        reader_eq_byte h₃ (by decide),reader_eq_byte h₄ (by decide)]
    · rfl
    · exact fun _ => reader_safe_append (t := [110,117,108,108]) (by decide)
  · contradiction

private theorem reader_ws_safe {w r : List UInt8} (hw : Ws w) (hr : NoSurrogateBytes r) :
    NoSurrogateBytes (w ++ r) := by
  apply reader_safe_append _ hr
  intro h
  have := hw 237 h
  contradiction

private theorem reader_run_blanks {b : ByteArray} {s : Bool} {n lim dep f i e : Nat}
    {st : List Bool} {m : Json.Mode}
    (h : Json.valueEnd b s lim n f i dep st m = some e)
    (hne : m = .after → st = [] → False) :
    ∃ w g j, Ws w ∧ j = i+w.length ∧ slice ⟨b,i,n⟩ = w ++ slice ⟨b,j,n⟩ ∧
      g < f ∧ j < n ∧ Json.isWs (Json.byteAt b n j) = false ∧
      Json.valueEnd b s lim n (g+1) j dep st m = some e := by
  induction f generalizing i with
  | zero => contradiction
  | succ f ih =>
    have h' := h
    rw [Json.valueEnd.eq_3 _ _ _ _ _ _ _ _ _ hne] at h'
    split at h'
    case isFalse => contradiction
    rename_i hi
    dsimp only at h'
    split at h'
    · rename_i ha
      obtain ⟨w,g,j,hw,hj,ht,hg,hi',hn,he⟩ := ih h'
      have hnz : Json.byteAt b n i ≠ 0 := by intro eq; rw [eq] at ha; contradiction
      refine ⟨_::w,g,j,List.forall_mem_cons.mpr ⟨ha,hw⟩,?_,?_,by omega,hi',hn,he⟩
      · rw [List.length_cons]; omega
      · rw [(reader_nonzero hnz).2,ht]; rfl
    · rename_i hn
      exact ⟨[],f,i,by simp [Ws],rfl,rfl,by omega,hi,by simpa using hn,h⟩

private theorem reader_after_sound {b : ByteArray} {s a : Bool} {n lim dep f i e : Nat}
    {st : List Bool} (h : Json.valueEnd b s lim n f i (dep+1) (a::st) .after = some e) :
    ∃ w g j, Ws w ∧ j = i+w.length+1 ∧ g < f ∧
      ((slice ⟨b,i,n⟩ = w ++ 44 :: slice ⟨b,j,n⟩ ∧
        Json.valueEnd b s lim n g j (dep+1) (a::st) (if a then .key false else .value false) = some e) ∨
       (slice ⟨b,i,n⟩ = w ++ (if a then 125 else 93) :: slice ⟨b,j,n⟩ ∧
        Json.valueEnd b s lim n g j dep st .after = some e)) := by
  obtain ⟨w,g,j,hw,hj,ht,hg,hi,hn,he⟩ := reader_run_blanks h (by simp)
  refine ⟨w,g,j+1,hw,by omega,hg,?_⟩
  rw [Json.valueEnd.eq_def] at he
  cases a <;> simp only [hi,hn,Bool.false_eq_true,↓reduceIte,Nat.add_sub_cancel] at he ⊢
  all_goals
    split at he
    · rename_i ha
      exact .inl ⟨by rw [ht, reader_eq_byte ha (by decide)], he⟩
    split at he
    · rename_i ha
      exact .inr ⟨by rw [ht, reader_eq_byte ha (by decide)], he⟩
    · contradiction

private theorem reader_colon_sound {b : ByteArray} {s : Bool} {n lim dep f i e : Nat}
    {st : List Bool} (h : Json.valueEnd b s lim n f i dep st .colon = some e) :
    ∃ w g j, Ws w ∧ j = i+w.length+1 ∧ g < f ∧ slice ⟨b,i,n⟩ = w ++ 58 :: slice ⟨b,j,n⟩ ∧
      Json.valueEnd b s lim n g j dep st (.value false) = some e := by
  obtain ⟨w,g,j,hw,hj,ht,hg,hi,hn,he⟩ := reader_run_blanks h (by simp)
  rw [Json.valueEnd.eq_def] at he
  simp only [hi,hn,Bool.false_eq_true,↓reduceIte] at he
  split at he
  · rename_i ha
    exact ⟨w,g,j+1,hw,by omega,hg,by rw [ht,reader_eq_byte ha (by decide)],he⟩
  · contradiction

private theorem reader_ws_join {w t r : List UInt8} {a : UInt8}
    (hw : Ws w) (ha : a ≠ 237) (he : t = w ++ a :: r)
    (hr : NoSurrogateBytes r) : NoSurrogateBytes t := by
  rw [he]
  exact reader_ws_safe hw (reader_safe_cons ha hr)

-- Invert a successful run up to the first return to the caller's stack.
-- A nonempty container consumes a value before it can take a comma.
private theorem reader_sound {b : ByteArray} {s : Bool} {lim n e : Nat}
    {f i : Nat} (h : Json.valueEnd b s lim n f i 0 [] (.value false) = some e)
    (hn : Json.isWs (Json.byteAt b n i) = false) :
    ∃ t v, Value lim t v ∧ e = i+t.length ∧ slice ⟨b,i,n⟩ = t ++ slice ⟨b,e,n⟩ ∧
      (s = true → NoSurrogateBytes (slice ⟨b,e,n⟩) → NoSurrogateBytes (slice ⟨b,i,n⟩)) := by
  -- The last implication propagates the file restriction backwards
  -- from the unconsumed suffix, including the byte across the boundary.
  let returns := fun (f i dep : Nat) (st : List Bool) (t : List UInt8) =>
    ∃ g j, g < f ∧ j = i+t.length ∧ slice ⟨b,i,n⟩ = t ++ slice ⟨b,j,n⟩ ∧
      (s = true → NoSurrogateBytes (slice ⟨b,j,n⟩) → NoSurrogateBytes (slice ⟨b,i,n⟩)) ∧
      Json.valueEnd b s lim n g j dep st .after = some e
  let val := fun f => ∀ {i dep : Nat} {st : List Bool} {ok : Bool},
    dep ≤ lim → Json.isWs (Json.byteAt b n i) = false → (ok = false ∨ Json.byteAt b n i ≠ 93) →
    Json.valueEnd b s lim n f i dep st (.value ok) = some e →
    ∃ t v, Value (lim-dep) t v ∧ returns f i dep st t
  let arr := fun f => ∀ {i dep : Nat} {st : List Bool} {ok : Bool},
    dep < lim → Json.valueEnd b s lim n f i (dep+1) (false::st) (.value ok) = some e →
    ∃ u xs, (Items (lim-(dep+1)) u xs ∨ ok = true ∧ Ws u ∧ xs = []) ∧
      returns f i dep st (u ++ [93])
  let obj := fun f => ∀ {i dep : Nat} {st : List Bool} {ok : Bool},
    dep < lim → Json.valueEnd b s lim n f i (dep+1) (true::st) (.key ok) = some e →
    ∃ u xs, (Members (lim-(dep+1)) u xs ∨ ok = true ∧ Ws u ∧ xs = []) ∧
      returns f i dep st (u ++ [125])
  have aux (f : Nat) : val f ∧ arr f ∧ obj f := by
    clear h hn
    induction f using Nat.strongRecOn with
    | ind f ih =>
      have hv : val f := by
        intro i dep st ok hd hn hc he
        cases f with
        | zero => contradiction
        | succ f =>
          rw [Json.valueEnd.eq_def] at he
          dsimp only at he
          split at he
          case isFalse => contradiction
          rw [hn,ite_eq_right (by decide : ¬ false = true)] at he
          split at he
          · rename_i ha
            split at he
            case isFalse => contradiction
            rename_i hd'
            obtain ⟨u,xs,hm,g,j,hg,hj,et,hs,eg⟩ := (ih f (by omega)).2.2 hd' he
            refine ⟨123 :: u ++ [125],.obj xs,?_,g,j,by omega,?_,?_,?_,eg⟩
            · rw [show lim-dep = lim-(dep+1)+1 by omega]
              rcases hm with hm | ⟨_,hw,rfl⟩
              · exact .obj _ _ _ hm
              · exact .emptyObj _ _ hw
            · simp only [List.length_append,List.length_cons,List.length_nil] at hj ⊢; omega
            · rw [reader_eq_byte ha (by decide),et]; simp only [List.append_assoc,List.cons_append]
            · intro hstr hr
              rw [reader_eq_byte ha (by decide)]
              exact reader_safe_cons (by decide) (hs hstr hr)
          split at he
          · rename_i ha
            split at he
            case isFalse => contradiction
            rename_i hd'
            obtain ⟨u,xs,hm,g,j,hg,hj,et,hs,eg⟩ := (ih f (by omega)).2.1 hd' he
            refine ⟨91 :: u ++ [93],.arr xs,?_,g,j,by omega,?_,?_,?_,eg⟩
            · rw [show lim-dep = lim-(dep+1)+1 by omega]
              rcases hm with hm | ⟨_,hw,rfl⟩
              · exact .arr _ _ _ hm
              · exact .emptyArr _ _ hw
            · simp only [List.length_append,List.length_cons,List.length_nil] at hj ⊢; omega
            · rw [reader_eq_byte ha (by decide),et]; simp only [List.append_assoc,List.cons_append]
            · intro hstr hr
              rw [reader_eq_byte ha (by decide)]
              exact reader_safe_cons (by decide) (hs hstr hr)
          split at he
          · rcases hc with rfl|hc <;> contradiction
          split at he
          · rename_i j hsc
            obtain ⟨t,v,ht,hj,et,hs⟩ := reader_scalar_sound hsc (lim-dep)
            exact ⟨_,_,ht,f,j,by omega,hj,et,hs,he⟩
          · contradiction
      refine ⟨hv,?_,?_⟩
      · intro i dep st ok hd he
        obtain ⟨w,g,k,hw,hk,ew,hg,hi,hn,eg⟩ := reader_run_blanks he (by simp)
        by_cases ha : Json.byteAt b n k = 93
        · rw [Json.valueEnd.eq_def] at eg
          simp +decide only [hi,ha,↓reduceIte] at eg
          cases ok
          · contradiction
          · refine ⟨w,[],.inr ⟨rfl,hw,rfl⟩,g,k+1,hg,by simp; omega,?_,?_,eg⟩
            · rw [ew,reader_eq_byte ha (by decide),List.append_assoc]; rfl
            · intro _ hr
              rw [ew,reader_eq_byte ha (by decide)]
              exact reader_ws_safe hw (reader_safe_cons (by decide) hr)
        have hv' : val (g+1) := by
          by_cases hgf : g+1 = f
          · rw [hgf]; exact hv
          · exact (ih _ (by omega)).1
        obtain ⟨t,v,ht,q,j,hq,hj,et,hs,eq⟩ := hv' (by omega) hn (.inr ha) eg
        obtain ⟨z,p,l,hz,hl,hp,eh⟩ := reader_after_sound eq
        rcases eh with ⟨ez,ep⟩ | ⟨ez,ep⟩
        · obtain ⟨u,vs,hu,a,y,ha',hy,eu,su,ea⟩ := (ih p (by omega)).2.1 hd ep
          rcases hu with hu|⟨hf,_⟩
          case inr => contradiction
          refine ⟨_,_,.inl (.cons _ w t z u v vs hw ht hz hu),a,y,by omega,?_,?_,?_,ea⟩
          · simp only [List.length_append,List.length_cons,List.length_nil] at hy ⊢; omega
          · rw [ew,et,ez,eu]; simp only [List.append_assoc,List.cons_append]
          · intro hstr hr
            rw [ew]
            exact reader_ws_safe hw (hs hstr (reader_ws_join hz (by decide) ez (su hstr hr)))
        · refine ⟨_,_,.inl (.one _ w t z v hw ht hz),p,l,by omega,?_,?_,?_,ep⟩
          · simp; omega
          · rw [ew,et,ez]; simp only [List.append_assoc,List.cons_append,List.nil_append]; rfl
          · intro hstr hr
            rw [ew]
            exact reader_ws_safe hw (hs hstr (reader_ws_join hz (by decide) ez hr))
      · intro i dep st ok hd he
        obtain ⟨w,g,k,hw,hk,ew,hg,hi,hn,eg⟩ := reader_run_blanks he (by simp)
        rw [Json.valueEnd.eq_def] at eg
        simp only [hi,hn,Bool.false_eq_true,↓reduceIte] at eg
        split at eg
        case isFalse =>
          split at eg
          case isFalse => contradiction
          rename_i ha
          cases ok
          · contradiction
          · refine ⟨w,[],.inr ⟨rfl,hw,rfl⟩,g,k+1,hg,by simp; omega,?_,?_,eg⟩
            · rw [ew,reader_eq_byte ha (by decide),List.append_assoc]; rfl
            · intro _ hr
              rw [ew,reader_eq_byte ha (by decide)]
              exact reader_ws_safe hw (reader_safe_cons (by decide) hr)
        rename_i ha
        split at eg
        · rename_i ke hke
          obtain ⟨key,cs,hkey,hke',ek,sk⟩ := reader_str_sound ha hke
          obtain ⟨u,b',c,hu,hc,hb,eu,eb⟩ := reader_colon_sound eg
          obtain ⟨l,m,a,hl,hal,el,hm,_,hna,em⟩ := reader_run_blanks eb (by simp)
          obtain ⟨t,v,ht,q,j,hq,hj,et,hs,eq⟩ := (ih (m+1) (by omega)).1 (by omega) hna (.inl rfl) em
          obtain ⟨z,p,o,hz,ho,hp,eh⟩ := reader_after_sound eq
          have safe (hstr : s = true) (hr : NoSurrogateBytes (slice ⟨b,j,n⟩)) :
              NoSurrogateBytes (slice ⟨b,i,n⟩) := by
            rw [ew]
            apply reader_ws_safe hw (sk hstr (reader_ws_join hu (by decide) eu _))
            rw [el]
            exact reader_ws_safe hl (hs hstr hr)
          rcases eh with ⟨ez,ep⟩|⟨ez,ep⟩
          · obtain ⟨r,vs,hr,d,y,hd',hy,er,sr,ed⟩ := (ih p (by omega)).2.2 hd ep
            rcases hr with hr|⟨hf,_⟩
            case inr => contradiction
            refine ⟨_,_,.inl (.cons _ w key u l t z r cs v vs hw hkey hu hl ht hz hr),
              d,y,by omega,?_,?_,?_,ed⟩
            · simp only [List.length_append,List.length_cons,List.length_nil] at hy ⊢; omega
            · rw [ew,ek,eu,el,et,ez,er]; simp only [List.append_assoc,List.cons_append]
            · exact fun hstr hrest => safe hstr (reader_ws_join hz (by decide) ez (sr hstr hrest))
          · refine ⟨_,_,.inl (.one _ w key u l t z cs v hw hkey hu hl ht hz),p,o,by omega,?_,?_,?_,ep⟩
            · simp; omega
            · rw [ew,ek,eu,el,et,ez]; simp only [List.append_assoc,List.cons_append,List.nil_append]; rfl
            · exact fun hstr hrest => safe hstr (reader_ws_join hz (by decide) ez hrest)
        · contradiction
  obtain ⟨t,v,ht,g,j,_,hj,et,hs,eg⟩ := (aux f).1 (Nat.zero_le _) hn (.inl rfl) h
  cases g with
  | zero => contradiction
  | succ =>
    rw [Json.valueEnd.eq_2] at eg
    obtain rfl := Option.some.inj eg
    exact ⟨t,v,ht,hj,et,hs⟩

private theorem reader_whole (b : ByteArray) : slice ⟨b,0,b.size⟩ = b.toList := by
  simp [slice, reader_list, List.take_of_length_le]

private theorem reader_bom (b : ByteArray) :
    (Json.byteAt b b.size 0 = 239 ∧ Json.byteAt b b.size 1 = 187 ∧ Json.byteAt b b.size 2 = 191)
    ↔ ∃ r, b.toList = bom ++ r := by
  rw [← reader_whole]
  constructor
  · rintro ⟨ha,hb,hc⟩
    rw [reader_eq_byte ha (by decide),reader_eq_byte hb (by decide),reader_eq_byte hc (by decide)]
    exact ⟨_,rfl⟩
  · rintro ⟨r,h⟩
    obtain ⟨_,_,ha,h⟩ := reader_cons h
    obtain ⟨_,_,hb,h⟩ := reader_cons h
    exact ⟨ha,hb,(reader_cons h).2.2.1⟩

private theorem reader_skip_sound {b : ByteArray} {i : Nat} (hi : i ≤ b.size) :
    let j := Json.skipWs b b.size (b.size+1) i
    ∃ w, Ws w ∧ j = i+w.length ∧ j ≤ b.size ∧ slice ⟨b,i,b.size⟩ = w ++ slice ⟨b,j,b.size⟩ ∧
      Json.isWs (Json.byteAt b b.size j) = false := by
  suffices ∀ f, b.size-i < f →
      let j := Json.skipWs b b.size f i
      ∃ w, Ws w ∧ j = i+w.length ∧ j ≤ b.size ∧ slice ⟨b,i,b.size⟩ = w ++ slice ⟨b,j,b.size⟩ ∧
        Json.isWs (Json.byteAt b b.size j) = false from this _ (by omega)
  intro f hf
  induction f generalizing i with
  | zero => omega
  | succ f ih =>
    rw [Json.skipWs]
    split
    · rename_i ha
      have hn : Json.byteAt b b.size i ≠ 0 := by intro e; rw [e] at ha; contradiction
      obtain ⟨hl,he⟩ := reader_nonzero hn
      obtain ⟨w,hw,hj,hb,ht,hs⟩ := ih (i := i+1) (by omega) (by omega)
      refine ⟨_::w,List.forall_mem_cons.mpr ⟨ha,hw⟩,?_,hb,?_,hs⟩
      · rw [List.length_cons]; omega
      · rw [he,ht]; rfl
    · rename_i hn
      exact ⟨[],by simp [Ws],rfl,hi,rfl,by simpa using hn⟩

private theorem reader_safe_prefix {t w : List UInt8} (h : NoSurrogateBytes (t ++ w)) :
    NoSurrogateBytes t := by
  intro l x r e
  apply h l x (r ++ w)
  rw [e,List.append_assoc]; rfl

private theorem reader_safe_end {t w : List UInt8} (ht : NoSurrogateBytes t) (hw : Ws w) :
    NoSurrogateBytes (t ++ w) := by
  intro l x r e
  rcases List.append_eq_append_iff.mp e with ⟨u,_,he⟩|⟨u,hu,he⟩
  · exact reader_ws_safe hw (r := []) (by intro l x r he; simp at he) u x r (by simpa using he)
  · by_cases hx : x ∈ w
    · have hx' := hw x hx
      simp [isWs] at hx'
      rcases hx' with ((rfl|rfl)|rfl)|rfl <;> decide
    cases u with
    | nil => exact (hx (by change 237 :: x :: r = w at he; rw [← he]; simp)).elim
    | cons a u =>
      obtain ⟨rfl,he'⟩ := List.cons.inj he
      cases u with
      | nil => exact (hx (by change x :: r = w at he'; rw [← he']; simp)).elim
      | cons y u =>
        obtain ⟨rfl,_⟩ := List.cons.inj he'
        exact ht l _ u hu

private theorem reader_scan_sound {src : JsonSource} {b : ByteArray} {d : JsonDoc}
    (h : scanJson src b = some d) :
    d.text = b ∧ d.start ≤ d.stop ∧ d.stop ≤ d.text.size ∧ ∃ v, Text src b.toList v ∧ Holds d v := by
  have run : ∃ (s : Bool) (p e : Nat),
      (src = .file → s = true) ∧ (if src = .answer then Json.bomEnd b else 0) = p ∧
      Json.valueEnd b s (jsonDepth src) b.size (b.size+1)
        (Json.skipWs b b.size (b.size+1) p) 0 [] (.value false) = some e ∧
      Json.skipWs b b.size (b.size+1) e = b.size ∧ d = ⟨b,Json.skipWs b b.size (b.size+1) p,e⟩ := by
    unfold scanJson at h
    dsimp only at h
    split at h
    · rename_i e he
      split at h
      · rename_i hend
        refine ⟨_,_,e,?_,?_,he,hend,(Option.some.inj h).symm⟩
        · intro hf; subst src; rfl
        · cases src <;> rfl
      · contradiction
    · contradiction
  obtain ⟨s,p,e,hs,hp,he,hend,rfl⟩ := run
  have preamble : ∃ pre, (pre = [] ∨ src = .answer ∧ pre = bom) ∧
      p ≤ b.size ∧ b.toList = pre ++ slice ⟨b,p,b.size⟩ := by
    cases src with
    | file =>
      change 0 = p at hp
      subst p
      exact ⟨[],.inl rfl,Nat.zero_le _,(reader_whole b).symm⟩
    | answer =>
      change Json.bomEnd b = p at hp
      unfold Json.bomEnd at hp
      split at hp
      · rename_i hb
        obtain ⟨r,hr⟩ := (reader_bom b).mp hb
        rw [← reader_whole] at hr
        have hl := reader_bound hr
        have er := reader_rest hr
        subst p
        refine ⟨bom,.inr ⟨rfl,rfl⟩,hl,?_⟩
        rw [← reader_whole b,hr]; exact congrArg (bom ++ ·) er.symm
      · subst p
        exact ⟨[],.inl rfl,Nat.zero_le _,(reader_whole b).symm⟩
  obtain ⟨pre,hpre,hpb,ep⟩ := preamble
  obtain ⟨w,hw,hi,hb,ew,hn⟩ := reader_skip_sound hpb
  generalize hi' : Json.skipWs b b.size (b.size+1) p = i at he hi hb ew hn ⊢
  obtain ⟨t,v,hv,het,et,safe⟩ := reader_sound he hn
  have hl := reader_bound et
  have heb : e ≤ b.size := by omega
  obtain ⟨z,hz,_,_,ez,_⟩ := reader_skip_sound heb
  rw [hend, show slice ⟨b,b.size,b.size⟩ = [] by simp [slice],List.append_nil] at ez
  refine ⟨rfl,show i ≤ e by omega,heb,v,⟨pre,w,t,z,?_,hpre,hw,hz,hv,?_⟩,jsonDepth src,?_⟩
  · rw [ep,ew,et,ez]; simp only [List.append_assoc]
  · intro hf
    have hstr : s = true := hs hf
    have hsafe := safe hstr (by
      rw [ez, ← List.append_nil z]
      exact reader_ws_safe hz (by intro l x r he; simp at he))
    rw [et] at hsafe
    exact reader_safe_prefix hsafe
  · change Value _ (slice ⟨b,i,e⟩) _
    rw [het,reader_slice et]
    exact hv

private theorem reader_accept {src : JsonSource} {b : ByteArray} {v : Json}
    (h : Text src b.toList v) : ∃ d, scanJson src b = some d := by
  obtain ⟨pre,w,t,z,he,hp,hw,hz,hv,hs⟩ := h
  have hl := congrArg List.length he
  simp only [reader_list, Array.length_toList, ByteArray.size_data,List.length_append] at hl
  simp only [List.append_assoc] at he
  have hpre : (if src = .answer then Json.bomEnd b else 0) = pre.length := by
    rcases hp with rfl|⟨rfl,rfl⟩
    · split
      · unfold Json.bomEnd
        rw [ite_eq_right]
        · rfl
        · intro ha
          obtain ⟨r,hr⟩ := (reader_bom b).mp ha
          rw [he,List.nil_append] at hr
          cases w with
          | nil =>
            obtain ⟨a,u,rfl,_,hne,_⟩ := reader_start hv
            exact hne (List.cons.inj hr).1
          | cons a w =>
            have ha := hw a (by simp)
            rw [(List.cons.inj hr).1] at ha
            contradiction
      · rfl
    · rw [ite_eq_left rfl,Json.bomEnd,ite_eq_left ((reader_bom b).2 ⟨_,he⟩)]
      rfl
  rw [← reader_whole b] at he
  have ew : slice ⟨b,pre.length,b.size⟩ = w ++ (t ++ z) := by
    simpa only [Nat.zero_add] using reader_rest he
  have et := reader_rest ew
  have ez := reader_rest et
  have es := reader_skip hw ew (by obtain ⟨_,_,rfl,hn,_⟩ := reader_start hv; exact hn)
  have ee : Json.skipWs b b.size (b.size+1) (pre.length+w.length+t.length) = b.size := by
    rw [← List.append_nil z] at ez
    rw [reader_skip hz ez (by rfl)]
    exact hl.symm
  have hr : z.headD 0 ∈ [0,32,9,10,13,44,93,125] := by
    cases z with
    | nil => decide
    | cons a z =>
      have ha := hz a (by simp)
      simp [isWs] at ha
      rcases ha with ((rfl|rfl)|rfl)|rfl <;> simp
  have ev := reader_value (s := decide (src = .file)) (lim := jsonDepth src) hv et hr
    (by intro hstr; rw [et]; exact reader_safe_end (hs (of_decide_eq_true hstr)) hz)
    (.inl (Nat.le_refl _))
  cases src with
  | answer =>
    change Json.bomEnd b = pre.length at hpre
    change Json.valueEnd b false (jsonDepth .answer) _ _ _ _ _ _ = _ at ev
    unfold scanJson
    dsimp only
    rw [hpre,es,ev]
    dsimp only
    rw [ite_eq_left ee]
    exact ⟨_,rfl⟩
  | file =>
    change 0 = pre.length at hpre
    change Json.valueEnd b true (jsonDepth .file) _ _ _ _ _ _ = _ at ev
    rw [← hpre] at es ev ee
    unfold scanJson
    dsimp only
    rw [es,ev]
    dsimp only
    rw [ite_eq_left ee]
    exact ⟨_,rfl⟩

/-- **The reader.** `scanJson` accepts exactly the texts of `Text`, and its slice holds the value:
the meaning the statements below rest on. -/
theorem scanJson_spec (src : JsonSource) (b : ByteArray) :
    (∃ d, scanJson src b = some d) ↔ ∃ v, Text src b.toList v := by
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨_,_,_,v,hv,_⟩ := reader_scan_sound hd
    exact ⟨v,hv⟩
  · rintro ⟨v,hv⟩
    exact reader_accept hv

/-- **The reader** (the slice). The slice lies in the text  and holds the value. -/
theorem scanJson_slice {src : JsonSource} {b : ByteArray} {d : JsonDoc} (h : scanJson src b = some d) :
    d.text = b ∧ d.start ≤ d.stop ∧ d.stop ≤ d.text.size ∧ ∃ v, Text src b.toList v ∧ Holds d v := by
  exact reader_scan_sound h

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

/-- The text of independent.py:179, with the newline of `print`. -/
def notEvidenceText (loc : List UInt8) : List UInt8 :=
  bytesOf "This is not evidence this checker can read: " ++ loc ++
    bytesOf " is not as the protocol requires." ++ [0x0A]

/-- The note of independent.py:187-191 : only for a file that spells
`packageKind` in camelCase as early evidence and a result with an inclusion; a changed hash wins
over a changed height; a block replaced at the same height gives no note. -/
def note (e : Evidence) (r : Report) : List UInt8 :=
  if e.rawEarly = true ∧ r.chain.finality ≠ .noInclusion then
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
to an ASCII hexadecimal digit or blank: probe of 14 Dec, every code point), then `fromhexSpec`. No
length check (spec section 3.2). `none` exactly where the Python raises `ValueError`. -/
def digestOfTextSpec (t : List UInt8) : Option (List UInt8) :=
  (utf8Decode t).bind (fun cs =>
    fromhexSpec (((cs.dropWhile isPySpace).reverse.dropWhile isPySpace).reverse.map lowerC))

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
  | .sha256Text => "sha256_text"
  | .signersFile => "signers_file"
  | .signersShape => "signers_shape"
  | .transactionRaw => "transaction_raw"
  | .attemptRaw => "attempt_raw"
  | .integerDigits => "integer_digits"
  | .chainIdZero => "chain_id_zero"
  | .naiveActiveFrom => "naive_active_from"
  | .blockNumberKey => "block_number_key"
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
`camelKind`: the top-level object has the key `packageKind`; `camelBlockNumber`: `inclusion` is
an object with the key `blockNumber` (independent.py:181, :190). -/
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
                 transaction := tx, inclusion := inc, hasFinality := fin.isSome, otherAttempts := others,
                 camelKind := hasKey kvs "packageKind",
                 camelBlockNumber := (match fieldVal kvs (.one "inclusion") with
                   | some (.obj ikvs) => hasKey ikvs "blockNumber"
                   | _ => false) }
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

open Spec

/-- **W8.** The reason codes are the Python's (checks.py, independent.py; spec section 2.3). -/
theorem W8 (r : ChainReason) : r.name = bytesOf (reasonCode r) := by
  cases r <;> decide +kernel

/-- **W9.** The refusal sites' names (the Lean's own, DIS-27: the one line a refused run prints
names the site). -/
theorem W9 (why : Refusal) : why.name = bytesOf (refusalCode why) := by
  cases why <;> decide +kernel

namespace Spec

/-- A provider failure as `check_identity` reports it. -/
def failOf : Answer → Option ProviderFail
  | .unreachable => some .unreachable
  | .rpcError => some .rpcError
  | .result _ => none

/-- **`check_identity(chain_id, genesis)`** (chain.py:221-228; `chain_id` and `block` at
chain.py:154-160, 174-179): ask the chain id; a failure ends there (`failed`), a malformed answer
is `failed .malformed`, another chain id is `mismatch`; with a genesis given (not empty: `if
genesis_hash`), ask block 0, not full: a failure or malformed answer as before, `null` is a provider gap,
another hash is `mismatch`; else `pass`. No signature recovery (work 0). -/
def identityOf (cid : Nat) (g : Option (List UInt8)) : List Answer → SubRun IdentityEnd
  | [] => .starved [.chainId] 0
  | .unreachable :: _ => .done (.failed .unreachable) [.chainId] 0
  | .rpcError :: _ => .done (.failed .rpcError) [.chainId] 0
  | .result d :: rest =>
    match quantity d with
    | none => .done (.failed .malformed) [.chainId] 0
    | some c =>
      if c ≠ cid then .done .mismatch [.chainId] 0
      else if g.getD [] = [] then .done .pass [.chainId] 0
      else
        let qs := [Question.chainId, .block (.num 0) false]
        match rest with
        | [] => .starved qs 0
        | .unreachable :: _ => .done (.failed .unreachable) qs 0
        | .rpcError :: _ => .done (.failed .rpcError) qs 0
        | .result d1 :: _ =>
          match readBlock d1 with
          | .malformed => .done (.failed .malformed) qs 0
          | .absent => .done (.failed .unreachable) qs 0
          | .ok b => if some b.hash = g then .done .pass qs 0 else .done .mismatch qs 0

/-- How a list of questions fared: all answered with well-formed results (`all`, their slices),
the `k`-th (from 0) answered with a failure or a malformed result (`stop k`), or the answers ran
out at the `k`-th (`short k`). -/
inductive Asked where
  | all (ds : List JsonDoc)
  | stop (k : Nat)
  | short (k : Nat)

/-- Ask the questions in order, each answer read before the next question (`await` in turn). -/
def askAll : List Question → List Answer → Nat → Asked
  | [], _, _ => .all []
  | _ :: _, [], k => .short k
  | q :: qs, a :: as, k =>
    match a with
    | .result d =>
      if malformedFor q d then .stop k
      else match askAll qs as (k + 1) with
        | .all ds => .all (d :: ds)
        | o => o
    | _ => .stop k

/-- A block read that is not malformed: the block, or `none` for `null`. -/
def blockOrNull (d : JsonDoc) : Option Block :=
  match readBlock d with
  | .ok b => some b
  | _ => none

/-- A receipt read that is not malformed: the receipt, or `none` for `null`. -/
def receiptOrNull (d : JsonDoc) : Option Receipt :=
  match readReceipt d with
  | .ok r => some r
  | _ => none

/-- fresh_check's four questions after identity (checks.py:39-42). -/
def freshFour (env : FreshEnv) : List Question :=
  [.block .finalized false, .receipt env.txHash, .block (.num env.number) false, .block .finalized false]

/-- First require all three blocks, then the receipt. Only then judge
the heads and compare the returned facts to the claimed inclusion. -/
def freshTests (env : FreshEnv) (before : Option Block) (rc : Option Receipt) (blk : Option Block)
    (after : Option Block) : FreshEnd :=
  match before, after, blk with
  | some b, some a, some k =>
    match rc with
    | none => .verdict ⟨.unavailable, .pruned⟩
    | some r =>
      if r.blockHash = k.hash ∧ k.txAt r.transactionIndex = none then .verdict ⟨.unavailable, .providerUnreachable⟩
      else if a.number + 1 < b.number ∨ (a.number = b.number ∧ a.hash ≠ b.hash) then .verdict ⟨.unavailable, .inconsistentView⟩
      else if b.number < env.number then
        if k.number = env.number ∧ r.txHash = env.txHash ∧ r.blockNumber = env.number ∧
            r.blockHash = env.blockHash ∧ r.transactionIndex = env.index ∧ k.hash = env.blockHash ∧
            k.txAt env.index = some env.txHash then .verdict ⟨.unavailable, .notFinal⟩
        else .verdict ⟨.unavailable, .inconsistentView⟩
      else if a.number < env.number then .verdict ⟨.unavailable, .inconsistentView⟩
      else if k.number ≠ env.number ∨ r.txHash ≠ env.txHash then .verdict ⟨.unavailable, .providerUnreachable⟩
      else if r.blockHash ≠ k.hash ∧ (r.blockNumber = k.number ∨
          (k.hash = env.blockHash ∧ k.txAt env.index = none)) then .verdict ⟨.unavailable, .inconsistentView⟩
      else if r.status = 1 ∧ r.blockNumber = env.number ∧ r.blockHash = env.blockHash ∧
          r.transactionIndex = env.index ∧ k.hash = env.blockHash ∧ k.txAt env.index = some env.txHash
      then .valid k
      else .verdict ⟨.inconsistent, .contradictsFinalizedHistory⟩
  | _, _, _ => .verdict ⟨.unavailable, .providerUnreachable⟩

/-- **`fresh_check(network, provider, None, raw, tx_hash, sender, commit, number, block_hash,
index)`** (checks.py:26-54), whole: the local check (a refusal is `invalid` with its `LOCAL`
reason; a chain id of 0 is refused, `chain_id_zero`), the stated hash (`invalid`, `signature`),
`check_identity` (any end but `pass` is `unavailable`, `provider_unreachable`: chain.py's
`provider_identity` too, as fresh_check catches every `ChainUnavailable`), then the four
questions, each answered before the next (a failure or malformed answer: `unavailable`,
`provider_unreachable`), then `freshTests`. Work 1: the local check. -/
def freshOf (env : FreshEnv) (ans : List Answer) : SubRun FreshEnd :=
  match Transaction.check env.raw env.chainId env.sender (some env.expected) with
  | .error .noReason => .refused .chainIdZero [] 1
  | .error (.reason r) => .done (.verdict ⟨.invalid, localReason r⟩) [] 1
  | .ok t =>
    if t.hash ≠ env.txHash then .done (.verdict ⟨.invalid, .signature⟩) [] 1
    else
      match identityOf env.chainId env.genesis ans with
      | .starved qs _ => .starved qs 1
      | .refused why qs _ => .refused why qs 1
      | .done .pass qs _ =>
        match askAll (freshFour env) (ans.drop qs.length) 0 with
        | .short k => .starved (qs ++ (freshFour env).take (k + 1)) 1
        | .stop k => .done (.verdict ⟨.unavailable, .providerUnreachable⟩) (qs ++ (freshFour env).take (k + 1)) 1
        | .all [d0, d1, d2, d3] =>
          .done (freshTests env (blockOrNull d0) (receiptOrNull d1) (blockOrNull d2) (blockOrNull d3))
            (qs ++ freshFour env) 1
        | .all _ => .done (.verdict ⟨.unavailable, .providerUnreachable⟩) (qs ++ freshFour env) 1
      | .done _ qs _ => .done (.verdict ⟨.unavailable, .providerUnreachable⟩) qs 1

/-- Whether a verdict's status is `s` (`VerdictStatus` has no decidable equality). -/
def statusIs (v : Verdict) (s : VerdictStatus) : Bool :=
  match v.status, s with
  | .invalid, .invalid => true
  | .inconsistent, .inconsistent => true
  | .unavailable, .unavailable => true
  | _, _ => false

/-- Whether a stated time is the aware moment `t`. -/
def isAwareAt (s : StatedTime) (t : Int) : Bool :=
  match s with
  | .aware u => u == t
  | .naive _ => false

/-- `Matches` as a test: the commitment recomputed from the digest and the opening is the file's
(independent.py:82-84). -/
def matchesB (e : Evidence) : Bool :=
  match commitment e.documentSha256 e.opening with
  | .ok c => c == e.commitment
  | .error _ => false

/-- A chain result with the defaults of `ChainResult` (protocol.py:174-184): finality `none`,
every other field absent. -/
def bare (s : ChainStatus) (why : Option ChainReason) : ChainReport :=
  { status := s, finality := .noInclusion, reason := why, checkedAt := none, chainId := none,
    transactionHash := none, blockNumber := none, blockHash := none, provisionalTime := none,
    recordedTime := none }

/-- The facts verify states (independent.py:100-101, updated at :112-113 from what locate found):
the chain id, the transaction hash, the block number and hash, `checkedAt`, the provisional time. -/
structure Facts where
  chainId : Nat
  txHash : List UInt8
  number : Nat
  blockHash : List UInt8
  checkedAt : Moment
  provisional : Option Moment

/-- A chain result with the facts. -/
def withFacts (s : ChainStatus) (f : Finality) (why : Option ChainReason) (fs : Facts) : ChainReport :=
  { status := s, finality := f, reason := why, checkedAt := some fs.checkedAt, chainId := some fs.chainId,
    transactionHash := some fs.txHash, blockNumber := some fs.number, blockHash := some fs.blockHash,
    provisionalTime := fs.provisional, recordedTime := none }

/-- `except Verdict as v` (independent.py:131-145), with the located transaction's status when
locate found one. -/
def verdictReport (k : PackageKind) (loc : Option Located) (v : Verdict) (fs : Facts) : ChainReport :=
  if v.reason = .notFinal ∧ k ≠ .evidence then
    withFacts .pending .included
      (some (if (loc.map Located.status).any (· ≠ 1) then .execution else .notFinal)) fs
  else if v.reason = .notInFinalHistory then withFacts .pending .noInclusion (some .notInFinalHistory) fs
  else if loc.isSome && statusIs v .inconsistent then
    if (loc.map Located.status).any (· ≠ 1) then withFacts .invalid .noInclusion (some .execution) fs
    else withFacts .unavailable .noInclusion (some .inconsistentView) fs
  else if statusIs v .unavailable then withFacts .unavailable .noInclusion (some v.reason) fs
  else withFacts .invalid .noInclusion (some v.reason) fs

/-- `any(start <= block.timestamp for start in starts)` (independent.py:119), in order: `some
true` at the first aware start at or before `t`, `none` (the Python raises `TypeError`) at a
naive start met first, `some false` when none qualifies. -/
def anyStartBy (t : Moment) : List StatedTime → Option Bool
  | [] => some false
  | .aware u :: rest => if u ≤ t then some true else anyStartBy t rest
  | .naive _ :: _ => none

/-- After fresh_check passed with the block `blk` (independent.py:117-123). -/
def validReport (e : Evidence) (inc : Inclusion) (st : Option (List StatedTime)) (blk : Block) (fs : Facts) :
    Option ChainReport :=
  let t : Moment := blk.timestamp * 1000000
  if e.kind = .evidence ∧ isAwareAt inc.blockTime t = false then some (withFacts .invalid .noInclusion (some .blockTime) fs)
  else
    match st with
    | none => some { withFacts .valid .finalized none fs with provisionalTime := none, recordedTime := some t }
    | some starts =>
      match anyStartBy t starts with
      | none => none
      | some false => some (withFacts .invalid .noInclusion (some .senderNotInSignerHistory) fs)
      | some true => some { withFacts .valid .finalized none fs with provisionalTime := none, recordedTime := some t }

/-- The result around a chain result (independent.py:84-85, 142-144). -/
def reportOf (e : Evidence) (doc : Option Document) (c : ChainReport) : Report :=
  { document := doc.map (fun d => ⟨d.kind, decide (d.digest = e.documentSha256)⟩),
    commitment := ⟨matchesB e⟩, chain := c,
    evidenceReady := decide (e.kind = .evidence ∨ (e.kind = .evidenceBeforeFinality ∧ c.status = .valid)) }

/-- Shift a sub-run's questions and work behind those already asked. -/
def after {α : Type} (qs : List Question) (w : Nat) : SubRun α → SubRun α
  | .done x qs' w' => .done x (qs ++ qs') (w + w')
  | .refused why qs' w' => .refused why (qs ++ qs') (w + w')
  | .starved qs' w' => .starved (qs ++ qs') (w + w')

/-- fresh_check's environment as verify builds it (independent.py:96-99, 112, 114). -/
def freshEnvOf (e : Evidence) (cid : Nat) (s20 pl raw th : List UInt8) (n : Nat) (bh : List UInt8) (i : Nat) :
    FreshEnv :=
  { chainId := cid, genesis := e.network.genesisHash, raw := raw, txHash := th, sender := s20, expected := pl,
    number := n, blockHash := bh, index := i }

/-- fresh_check and what follows it, with the facts `fs` and the questions and work so far. -/
def freshStage (e : Evidence) (inc : Inclusion) (st : Option (List StatedTime)) (loc : Option Located)
    (env : FreshEnv) (fs : Facts) (qs : List Question) (w : Nat) (ans : List Answer) (doc : Option Document) :
    SubRun Report :=
  match freshCheckRun env (ans.drop qs.length) with
  | .starved qs' w' => .starved (qs ++ qs') (w + w')
  | .refused why qs' w' => .refused why (qs ++ qs') (w + w')
  | .done (.verdict v) qs' w' => .done (reportOf e doc (verdictReport e.kind loc v fs)) (qs ++ qs') (w + w')
  | .done (.valid blk) qs' w' =>
    match validReport e inc st blk fs with
    | none => .refused .naiveActiveFrom (qs ++ qs') (w + w')
    | some c => .done (reportOf e doc c) (qs ++ qs') (w + w')

/-- **`verify`** (independent.py:76-145) over the answers, as the composition of the sub-machines
under test. The early endings (no transaction or inclusion; the commitment does not match; an
empty signer history) ask nothing; the conversions of :97-99 refuse in their order (`int` of the
chain id, `fromhex` of `raw`, `int` of the block number and the index); verify's identity check
(`mismatch` is `wrong_network`, any other failure `provider_unreachable`); for early evidence the
stated hash (`invalid`, `signature`), every other attempt's `fromhex` (refused at the first odd
one, before locate), locate (a verdict is mapped by `verdictReport` with no located transaction;
`found` replaces the facts and fresh_check's block); then fresh_check (`freshStage`). `now` is
`checkedAt`. -/
def verifyOf (e : Evidence) (doc : Option Document) (st : Option (List StatedTime)) (back ahead : Nat)
    (now : Moment) (ans : List Answer) : SubRun Report :=
  match e.transaction, e.inclusion with
  | some t, some inc =>
    if matchesB e = false then .done (reportOf e doc (bare .notChecked none)) [] 0
    else if st.any List.isEmpty then .done (reportOf e doc (bare .invalid (some .senderNotInSignerHistory))) [] 0
    else
      match pyInt e.network.chainId, hexBytes t.raw, pyInt inc.blockNumber, pyInt inc.transactionIndex with
      | none, _, _, _ => .refused .integerDigits [] 0
      | some _, none, _, _ => .refused .transactionRaw [] 0
      | some _, some _, none, _ => .refused .integerDigits [] 0
      | some _, some _, some _, none => .refused .integerDigits [] 0
      | some cid, some raw, some n, some i =>
        let fs : Facts := ⟨cid, t.hash, n, inc.blockHash, now, none⟩
        match senderBytes t, payload e.commitment with
        | some s20, .ok pl =>
          match identityRun cid e.network.genesisHash ans with
          | .starved qs w => .starved qs w
          | .refused why qs w => .refused why qs w
          | .done (.failed _) qs w => .done (reportOf e doc (withFacts .unavailable .noInclusion (some .providerUnreachable) fs)) qs w
          | .done .mismatch qs w => .done (reportOf e doc (withFacts .unavailable .noInclusion (some .wrongNetwork) fs)) qs w
          | .done .pass qs w =>
            if e.kind = .evidenceBeforeFinality then
              if Keccak.keccak256 raw ≠ t.hash then .done (reportOf e doc (withFacts .invalid .noInclusion (some .signature) fs)) qs w
              else
                match optAll (e.otherAttempts.map hexBytes) with
                | none => .refused .attemptRaw qs w
                | some others =>
                  match locateRun (locEnv t cid s20 pl raw others n back ahead) (ans.drop qs.length) with
                  | .starved qs' w' => .starved (qs ++ qs') (w + w')
                  | .refused why qs' w' => .refused why (qs ++ qs') (w + w')
                  | .done (.verdict v) qs' w' => .done (reportOf e doc (verdictReport e.kind none v fs)) (qs ++ qs') (w + w')
                  | .done (.found l) qs' w' =>
                    freshStage e inc st (some l) (freshEnvOf e cid s20 pl l.raw l.txHash l.number l.blockHash l.index)
                      ⟨cid, l.txHash, l.number, l.blockHash, now, some (l.time * 1000000)⟩ (qs ++ qs') (w + w') ans doc
            else
              freshStage e inc st none (freshEnvOf e cid s20 pl raw t.hash n inc.blockHash i) fs qs w ans doc
        | _, _ => .refused .transactionRaw [] 0
  | _, _ => .done (reportOf e doc (bare .pending (some .noInclusionInBackup))) [] 0

end Spec

theorem identity_spec (cid : Nat) (g : Option (List UInt8)) (ans : List Answer) :
    identityRun cid g ans = identityOf cid g ans := by
  cases ans with
  | nil => rfl
  | cons a rest =>
    cases a with
    | result d =>
      simp only [identityRun, identityStart, drive, identityStep, identityOf]
      cases quantity d with
      | none => simp [drive]
      | some c =>
        dsimp only
        split
        · simp [drive]
        split
        · simp [drive]
        cases rest with
        | nil => rfl
        | cons a' rest' =>
          cases a' with
          | result d' =>
            simp only [drive, identityStep]
            cases readBlock d' <;> simp [drive] <;> split <;> simp [drive]
          | _ => simp [drive, identityStep]
    | _ => simp [identityRun, identityStart, drive, identityStep, identityOf]

private theorem drive_within {σ τ α β : Type} (step : σ → Answer → Move σ α)
    (outer : τ → Answer → Move τ β) (work : σ → Nat) (total : τ → Nat)
    (wrap : σ → τ) (k : α → Nat → Move τ β) (w : Nat)
    (hw : ∀ s, total (wrap s) = w + work s)
    (hs : ∀ s a, outer (wrap s) a = (step s a).within work wrap k)
    (m : Move σ α) (ans : List Answer) (pre : List Question) :
    drive outer total (m.within work wrap k) (ans.drop pre.length) pre.reverse =
      match drive step work m (ans.drop pre.length) [] with
      | .done x qs n => drive outer total (k x n) (ans.drop (pre ++ qs).length) (pre ++ qs).reverse
      | .starved qs n => .starved (pre ++ qs) (w + n)
      | .refused why qs n => .refused why (pre ++ qs) (w + n) := by
  suffices ∀ (as : List Answer) (acc : List Question), ans.drop (pre ++ acc.reverse).length = as →
      drive outer total (m.within work wrap k) as (acc ++ pre.reverse) =
        match drive step work m as acc with
        | .done x qs n => drive outer total (k x n) (ans.drop (pre ++ qs).length) (pre ++ qs).reverse
        | .starved qs n => .starved (pre ++ qs) (w + n)
        | .refused why qs n => .refused why (pre ++ qs) (w + n) by
    exact this _ [] (by simp)
  intro as
  induction as generalizing m with
  | nil =>
    intro acc h
    cases m with
    | done => simp only [Move.within, drive, h, List.reverse_append, List.reverse_reverse]
    | _ => simp [Move.within, drive, hw]
  | cons a as ih =>
    intro acc h
    cases m with
    | ask q s =>
      simp only [Move.within, drive, hs]
      apply ih (m := step s a) (q :: acc)
      have hh := congrArg (List.drop 1) h
      simpa [List.drop_drop, Nat.add_assoc] using hh
    | done x s =>
      simp only [Move.within, drive, h, List.reverse_append, List.reverse_reverse]
    | refused => simp [Move.within, drive, hw]

private theorem identity_zero (cid : Nat) (g : Option (List UInt8)) (ans : List Answer) :
    (identityOf cid g ans).work = 0 := by
  unfold identityOf
  repeat' first | rfl | split

private theorem fresh_heads (env : FreshEnv) (b a : JsonDoc) (rc : Option Receipt) (blk : Option Block) :
    freshVerdict env (headFacts (readBlock b)) rc blk (headFacts (readBlock a)) =
      freshTests env (blockOrNull b) rc blk (blockOrNull a) := by
  unfold blockOrNull
  cases readBlock b <;> cases readBlock a <;> cases blk <;> rfl

private theorem fresh_four (env : FreshEnv) (as : List Answer) (qs : List Question) :
    drive freshStep FreshState.work (freshAfterIdentity env .pass 1) as qs.reverse =
      match askAll (freshFour env) as 0 with
      | .short k => .starved (qs ++ (freshFour env).take (k + 1)) 1
      | .stop k => .done (.verdict ⟨.unavailable, .providerUnreachable⟩) (qs ++ (freshFour env).take (k + 1)) 1
      | .all [d0, d1, d2, d3] =>
        .done (freshTests env (blockOrNull d0) (receiptOrNull d1) (blockOrNull d2) (blockOrNull d3))
          (qs ++ freshFour env) 1
      | .all _ => .done (.verdict ⟨.unavailable, .providerUnreachable⟩) (qs ++ freshFour env) 1 := by
  have before (d : JsonDoc) :
      freshStep ⟨1, env, .before⟩ (.result d) =
      if malformedFor (.block .finalized false) d then freshFailed ⟨1, env, .before⟩
      else .ask (.receipt env.txHash) ⟨1, env, .receipt (headFacts (readBlock d))⟩ := by
    cases h : readBlock d <;> simp [freshStep, malformedFor, h, Read.isMalformed] <;> rfl
  have receipt (b : Head) (d : JsonDoc) :
      freshStep ⟨1, env, .receipt b⟩ (.result d) =
      if malformedFor (.receipt env.txHash) d then freshFailed ⟨1, env, .receipt b⟩
      else .ask (.block (.num env.number) false) ⟨1, env, .block b (receiptOrNull d)⟩ := by
    cases h : readReceipt d <;> simp [freshStep, malformedFor, receiptOrNull, h, Read.isMalformed] <;> rfl
  have block (b : Head) (rc : Option Receipt) (d : JsonDoc) :
      freshStep ⟨1, env, .block b rc⟩ (.result d) =
      if malformedFor (.block (.num env.number) false) d then freshFailed ⟨1, env, .block b rc⟩
      else .ask (.block .finalized false) ⟨1, env, .after b rc (blockOrNull d)⟩ := by
    cases h : readBlock d <;> simp [freshStep, malformedFor, blockOrNull, h, Read.isMalformed] <;> rfl
  have last (b : Head) (rc : Option Receipt) (k : Option Block) (d : JsonDoc) :
      freshStep ⟨1, env, .after b rc k⟩ (.result d) =
      if malformedFor (.block .finalized false) d then freshFailed ⟨1, env, .after b rc k⟩
      else .done (freshVerdict env b rc k (headFacts (readBlock d))) ⟨1, env, .before⟩ := by
    cases h : readBlock d <;> simp [freshStep, malformedFor, h, Read.isMalformed] <;> rfl
  unfold freshFour freshAfterIdentity
  iterate 4
    rcases as with _ | ⟨d | _ | _, as⟩
    · simp [drive, askAll]
    case rpcError => simp [drive, askAll, freshStep, freshFailed]
    case unreachable => simp [drive, askAll, freshStep, freshFailed]
    simp only [drive, askAll, before, receipt, block, last]
    split
    · simp [drive, freshFailed]
  simp [drive, fresh_heads]

/-- **fresh_spec**. The exact questions and ordered tests of fresh_check.
Any missing block gives provider_unreachable. With all blocks present,
a missing receipt gives pruned, even above the head. -/
theorem fresh_spec (env : FreshEnv) (ans : List Answer) : freshCheckRun env ans = freshOf env ans := by
  unfold freshCheckRun freshStart freshOf
  rw [recover]
  cases h : Transaction.check env.raw env.chainId env.sender (some env.expected) with
  | error err => cases err <;> simp [drive]
  | ok t =>
    dsimp only
    split
    · simp [drive]
    have hz := identity_zero env.chainId env.genesis ans
    have hrun := drive_within identityStep freshStep IdentityState.work FreshState.work
      (fun s => ⟨1 + s.work, env, .identity 1 s⟩) (fun x iw => freshAfterIdentity env x (1 + iw))
      1 (fun _ => rfl) (fun _ _ => rfl) (identityStart env.chainId env.genesis) ans []
    have hid := identity_spec env.chainId env.genesis ans
    unfold identityRun at hid
    simp only [List.length_nil, List.drop_zero, List.reverse_nil, List.nil_append,
      hid] at hrun
    rw [hrun]
    generalize identityOf env.chainId env.genesis ans = r at hz ⊢
    cases r with
    | done x qs w =>
      change w = 0 at hz
      subst w
      cases x with
      | pass => exact fresh_four env _ _
      | _ => simp [freshAfterIdentity, drive]
    | starved qs w | refused _ qs w =>
      change w = 0 at hz
      subst w
      rfl

private theorem machine_hex_loop (t acc : List UInt8) :
    bytesOfHexLoop t acc = (hexBytes t).map (acc.reverse ++ ·) := by
  induction t, acc using bytesOfHexLoop.induct with
  | case1 => simp [bytesOfHexLoop, hexBytes]
  | case2 => rfl
  | case3 a b rest acc x y h2 h1 ih =>
    rw [bytesOfHexLoop, hexBytes]
    change hexVal a = some x at h1
    change hexVal b = some y at h2
    simp only [show hexNibble = hexVal from rfl, h1, h2, ih]
    cases hexBytes rest <;> simp
  | case4 a b rest acc h =>
    rw [bytesOfHexLoop, hexBytes, show hexNibble = hexVal from rfl]
    change ∀ x y, hexVal a = some x → hexVal b = some y → False at h
    cases ha : hexVal a <;> cases hb : hexVal b <;> first | rfl | exact (h _ _ ha hb).elim

private theorem machine_hex (t : List UInt8) : bytesOfHex t = hexBytes t := by
  simp [bytesOfHex, machine_hex_loop]

private theorem machine_attempts (os acc : List (List UInt8)) :
    bytesOfHexAllLoop os acc = (optAll (os.map hexBytes)).map (acc.reverse ++ ·) := by
  induction os generalizing acc with
  | nil => simp [bytesOfHexAllLoop, optAll]
  | cons o os ih =>
    rw [bytesOfHexAllLoop, machine_hex, List.map_cons]
    cases hexBytes o <;> simp [optAll, ih, Function.comp_def]

private theorem machine_starts (t : Moment) (st : List StatedTime) : startBy t st = anyStartBy t st := by
  induction st with
  | nil => rfl
  | cons s ss ih => cases s <;> simp [startBy, anyStartBy, ih]

private theorem machine_valid (c : VerifyCtx) (b : Block) (fs : ChainFacts) :
    validChain c.e c.inc c.starts b fs =
      validReport c.e c.inc c.starts b
        ⟨fs.chainId, fs.txHash, fs.number, fs.blockHash, fs.checkedAt, fs.provisional⟩ := by
  unfold validChain validReport
  simp only [machine_starts]
  rfl

private theorem machine_fresh (c : VerifyCtx) (loc : Option Located) (env : FreshEnv)
    (fs : ChainFacts) (qs : List Question) (w : Nat) (ans : List Answer) :
    drive verifyStep VerifyState.work (freshFrom c loc env fs w) (ans.drop qs.length) qs.reverse =
      freshStage c.e c.inc c.starts loc env
        ⟨fs.chainId, fs.txHash, fs.number, fs.blockHash, fs.checkedAt, fs.provisional⟩ qs w ans c.doc := by
  unfold freshFrom freshStage freshCheckRun
  rw [drive_within freshStep verifyStep FreshState.work VerifyState.work
    (fun f => ⟨w + f.work, c, .fresh w loc fs f⟩) (fun x fw => afterFresh c loc fs x (w + fw)) w (fun _ => rfl) (fun _ _ => rfl)]
  cases drive freshStep FreshState.work (freshStart env) (ans.drop qs.length) [] with
  | done x qs' w' =>
    cases x with
    | verdict v =>
      simp only [afterFresh, drive, List.reverse_reverse]
      rfl
    | valid b =>
      simp only [afterFresh, machine_valid]
      split <;> rename_i h <;> simp only [h, drive, List.reverse_reverse] <;> rfl
  | _ => rfl

private theorem machine_locate (c : VerifyCtx) (env : LocateEnv)
    (qs : List Question) (w : Nat) (ans : List Answer) :
    drive verifyStep VerifyState.work
      ((locateStart env).within LocateState.work
        (fun l => ⟨w + l.work, c, .locate w l⟩) (fun x lw => afterLocate c x (w + lw)))
      (ans.drop qs.length) qs.reverse =
      match locateRun env (ans.drop qs.length) with
      | .done x qs' w' => drive verifyStep VerifyState.work (afterLocate c x (w + w'))
          (ans.drop (qs ++ qs').length) (qs ++ qs').reverse
      | .starved qs' w' => .starved (qs ++ qs') (w + w')
      | .refused why qs' w' => .refused why (qs ++ qs') (w + w') := by
  rw [drive_within locateStep verifyStep LocateState.work VerifyState.work
    (fun l => ⟨w + l.work, c, .locate w l⟩) (fun x lw => afterLocate c x (w + lw))
    w (fun _ => rfl) (fun _ _ => rfl) (locateStart env) ans qs]
  unfold locateRun
  cases drive locateStep LocateState.work (locateStart env) (ans.drop qs.length) [] <;> rfl

private theorem machine_identity (c : VerifyCtx) (cid : Nat) (g : Option (List UInt8)) (ans : List Answer) :
    drive verifyStep VerifyState.work
      ((identityStart cid g).within IdentityState.work
        (fun s => ⟨0 + s.work, c, .identity 0 s⟩) (fun x iw => afterIdentity c x (0 + iw))) ans [] =
      match identityRun cid g ans with
      | .done x qs w => drive verifyStep VerifyState.work (afterIdentity c x w) (ans.drop qs.length) qs.reverse
      | .starved qs w => .starved qs w
      | .refused why qs w => .refused why qs w := by
  have h := drive_within identityStep verifyStep IdentityState.work VerifyState.work
    (fun s => ⟨0 + s.work, c, .identity 0 s⟩) (fun x iw => afterIdentity c x (0 + iw))
    0 (fun _ => rfl) (fun _ _ => rfl) (identityStart cid g) ans []
  simp only [List.length_nil, List.reverse_nil, List.drop_zero, List.nil_append, Nat.zero_add] at h
  simp only [Nat.zero_add, identityRun]
  rw [h]
  cases drive identityStep IdentityState.work (identityStart cid g) ans [] <;> rfl

private theorem machine_verify (e : Evidence) (doc : Option Document)
    (st : Option (List StatedTime)) (back ahead : Nat) (now : Moment) (ans : List Answer) :
    verifyRun e doc st back ahead now ans = verifyOf e doc st back ahead now ans := by
  unfold verifyRun verifyStart verifyOf
  simp only [show commitmentMatches = matchesB from rfl, show intOfDigits = pyInt from rfl,
    sender20Of, machine_hex, senderBytes]
  rcases e.transaction with _ | t
  · simp only [drive]; rfl
  rcases e.inclusion with _ | inc
  · simp only [drive]; rfl
  dsimp only
  split
  · rw [drive]; rfl
  split
  · rw [drive]; rfl
  rcases pyInt e.network.chainId with _ | cid
  · simp [drive]
  rcases hexBytes t.raw with _ | raw
  · simp [drive]
  rcases pyInt inc.blockNumber with _ | n
  · simp [drive]
  rcases pyInt inc.transactionIndex with _ | i
  · simp [drive]
  rcases hexBytes (t.sender.drop 2) with _ | s20
  · simp [drive]
  rcases payload e.commitment with _ | pl
  · simp [drive]
  dsimp only
  rw [machine_identity]
  cases identityRun cid e.network.genesisHash ans with
  | done x qs w =>
    cases x with
    | pass =>
      simp only [afterIdentity]
      split
      · split
        · rw [drive, List.reverse_reverse]
          rfl
        simp only [machine_attempts, List.reverse_nil, List.nil_append]
        cases optAll (e.otherAttempts.map hexBytes) with
        | none => simp [drive]
        | some others =>
          simp only [Option.map_some, machine_locate, show locateEnvFor =
            (fun c os => locEnv c.t c.cid c.s20 c.pl c.raw os c.n c.back c.ahead) from rfl]
          cases locateRun (locEnv t cid s20 pl raw others n back ahead) (ans.drop qs.length) with
          | done y qs' w' =>
            cases y <;> simp only [afterLocate, machine_fresh, drive, List.reverse_reverse] <;> rfl
          | _ => rfl
      · rw [machine_fresh]; rfl
    | _ => simp only [afterIdentity, drive, List.reverse_reverse] <;> rfl
  | _ => rfl

/-- **verify_spec** . For evidence as the
file validator gives it, verify over the answers is `verifyOf`: the three sub-machines under test,
each on the answers after those consumed before it, with verify's own environments: fresh_check
is held to the file's block, number and index for final evidence and backups, and to the located
ones for early evidence; the reason of a provider failure is the procedure's (identity and
fresh_check: `provider_unreachable` or `wrong_network`; locate: its own verdict); a refusal or a
starved sub-run ends verify with the questions so far. -/
theorem verify_spec {v : Json} {e : Evidence} (hv : evidenceOf v = some e) (doc : Option Document)
    (st : Option (List StatedTime)) (back ahead : Nat) (now : Moment) (ans : List Answer) :
    verifyRun e doc st back ahead now ans = verifyOf e doc st back ahead now ans := by
  have _ := hv
  exact machine_verify e doc st back ahead now ans

private theorem slice_kinds {d : JsonDoc} {v : Json} (h : Holds d v) :
    (d.isString = (strOf v).isSome) ∧
    (d.isArray = match (generalizing := false) v with | .arr _ => true | _ => false) ∧
    (d.isObject = match (generalizing := false) v with | .obj _ => true | _ => false) ∧
    (d.isNull = match (generalizing := false) v with | .null => true | _ => false) ∧
    (d.isNumber = match (generalizing := false) v with | .num _ => true | _ => false) := by
  obtain ⟨_, hv⟩ := h
  generalize he : slice d = t at hv
  have head {a : UInt8} {r : List UInt8} (e : slice d = a :: r) : d.byte0 = a :=
    (reader_cons (b := d.text) (i := d.start) (n := d.stop) e).2.2.1
  cases hv
  case num hn =>
    obtain ⟨a, r, rfl, ha⟩ := reader_num_head hn
    simp only [JsonDoc.isString, JsonDoc.isArray, JsonDoc.isObject, JsonDoc.isNull,
      JsonDoc.isNumber, head he, strOf, Option.isSome, Bool.or_eq_true, beq_iff_eq,
      beq_eq_false_iff_ne]
    refine ⟨?_, ?_, ?_, ?_, ha⟩ <;> rintro rfl <;> contradiction
  case' str hs => obtain ⟨_, rfl, _⟩ := hs
  all_goals
    simp +decide [JsonDoc.isString, JsonDoc.isArray, JsonDoc.isObject, JsonDoc.isNull,
      JsonDoc.isNumber, head he, strOf]

private theorem slice_foldStr {d : JsonDoc} {v : Json} (h : Holds d v) {σ : Type}
    (f : σ → Nat → Option σ) (a : σ) :
    d.foldStr f a = (strOf v).bind (fun cs => cs.foldlM f a) := by
  unfold JsonDoc.foldStr
  rw [show (d.byte0 == 34) = (strOf v).isSome from (slice_kinds h).1]
  obtain ⟨b,i,n⟩ := d
  obtain ⟨_, hv⟩ := h
  generalize he : slice ⟨b,i,n⟩ = t at hv
  cases hv <;> try rfl
  case str cs hs =>
    obtain ⟨u,rfl,hu⟩ := hs
    obtain ⟨_,_,_,e⟩ := reader_cons he
    suffices ∀ {j fuel : Nat} {w xs}, Chars w xs → w.length < fuel →
        slice ⟨b,j,n⟩ = w ++ [34] → ∀ s, Checker.Json.strFold b n f fuel j s = xs.foldlM f s by
      exact this (fuel := n+1) hu (by have := reader_bound e; omega) e a
    intro j fuel w xs hw hf eq s
    induction hw generalizing j fuel s with
    | nil =>
      cases fuel with
      | zero => omega
      | succ =>
        obtain ⟨hi,_,ha,_⟩ := reader_cons eq
        rw [Checker.Json.strFold, Checker.Json.strStep, ite_eq_left hi, ha]
        rfl
    | cons p t c cs hp _ hn ih =>
      rw [List.append_assoc] at eq
      rw [List.length_append] at hf
      have := reader_piece_pos hp
      cases fuel with
      | zero => omega
      | succ k =>
        rw [Checker.Json.strFold, reader_piece hp hn eq (by simp), List.foldlM_cons]
        dsimp only
        cases f s c with
        | none => rfl
        | some y => exact ih (fuel := k) (by omega) (reader_rest eq) y

private theorem slice_items_aux {b : ByteArray} {i n fuel k : Nat} {t : List UInt8} {xs}
    (hm : Items k t xs) (h : slice ⟨b,i,n⟩ = t ++ [93]) (hf : n-i < fuel) :
    let j := Checker.Json.skipWs b n (n+1) i
    Checker.Json.byteAt b n j ≠ 93 ∧
    ∃ ps : List (JsonDoc × Json), ps.map Prod.snd = xs ∧ (∀ p ∈ ps, Holds p.1 p.2) ∧
      ∀ {σ : Type} (f : σ → JsonDoc → Option σ) (a : σ),
        Checker.Json.itemsFold b n f fuel j a = ps.foldlM (fun s p => f s p.1) a := by
  induction fuel generalizing i t xs with
  | zero => omega
  | succ fuel ih =>
    cases hm with
    | one _ w t u v hw hv hu
    | cons _ w t u more v vs hw hv hu hm =>
      simp only [List.append_assoc, List.cons_append] at h
      have h₁ := reader_rest h
      have h₂ := reader_rest h₁
      obtain ⟨_,_,hc,h₃⟩ := reader_cons (reader_rest h₂)
      obtain ⟨c,r,rfl,hc₀,_,hne⟩ := reader_start hv
      have e₀ := reader_skip hw h hc₀
      have e₁ := reader_skip hu h₂ (by rfl)
      have ev := reader_value (s := false) (lim := n) hv h₁ (reader_separator hu (by simp))
        (by simp) (.inr (Nat.le_refl n))
      let doc : JsonDoc := ⟨b,i+w.length,i+w.length+(c::r).length⟩
      have hd : Holds doc v := ⟨k, by unfold doc; rw [reader_slice h₁]; exact hv⟩
      dsimp only
      rw [e₀, (reader_cons h₁).2.2.1]
      refine ⟨hne, ?_⟩
      first
      | refine ⟨[(doc,v)], rfl, by simpa using hd, ?_⟩
        intro σ f a
        rw [Checker.Json.itemsFold, Checker.Json.skipValue, ev]
        dsimp only
        rw [e₁, hc, List.foldlM_cons]
        cases f a doc <;> rfl
      | obtain ⟨_,ps,hps,hrel,ih'⟩ := ih hm h₃ (by omega)
        refine ⟨(doc,v)::ps, by simp [hps], List.forall_mem_cons.mpr ⟨hd,hrel⟩, ?_⟩
        intro σ f a
        rw [Checker.Json.itemsFold, Checker.Json.skipValue, ev]
        dsimp only
        rw [e₁, hc, List.foldlM_cons]
        generalize f a doc = q
        cases q with
        | none => rfl
        | some s => exact ih' f s

private theorem slice_items {d : JsonDoc} {xs} (h : Holds d (.arr xs)) :
    ∃ ps : List (JsonDoc × Json), ps.map Prod.snd = xs ∧ (∀ p ∈ ps, Holds p.1 p.2) ∧
      ∀ {σ : Type} (f : σ → JsonDoc → Option σ) (a : σ),
        d.foldItems f a = ps.foldlM (fun s p => f s p.1) a := by
  obtain ⟨b,i,n⟩ := d
  obtain ⟨_, hv⟩ := h
  generalize he : slice ⟨b,i,n⟩ = t at hv
  cases hv with
  | emptyArr _ w hw =>
    obtain ⟨_,_,ha,ht⟩ := reader_cons he
    have hb := (reader_cons (reader_rest ht)).2.2.1
    refine ⟨[],rfl, by simp, ?_⟩
    intro σ f a
    simp [JsonDoc.foldItems, JsonDoc.byte0, ha, reader_skip hw ht (by rfl), hb]
  | arr _ _ _ hm =>
    obtain ⟨_,_,ha,ht⟩ := reader_cons he
    obtain ⟨hb,ps,hps,hrel,hi⟩ := slice_items_aux (fuel := n+1) hm ht (by omega)
    refine ⟨ps,hps,hrel,?_⟩
    intro σ f a
    simp only [JsonDoc.foldItems, JsonDoc.byte0, ha, beq_iff_eq, hb, ↓reduceIte]
    exact hi f a

private theorem slice_mapItems {d : JsonDoc} {xs} (h : Holds d (.arr xs)) :
    ∃ ps : List (JsonDoc × Json), ps.map Prod.snd = xs ∧ (∀ p ∈ ps, Holds p.1 p.2) ∧
      (∀ {σ : Type} (f : σ → JsonDoc → Option σ) (a : σ),
        d.foldItems f a = ps.foldlM (fun s p => f s p.1) a) ∧
      ∀ {α : Type} (g : JsonDoc → Option α), d.mapItems g = optAll (ps.map (fun p => g p.1)) := by
  obtain ⟨ps,hps,hrel,hi⟩ := slice_items h
  refine ⟨ps,hps,hrel,@hi,?_⟩
  intro α g
  rw [JsonDoc.mapItems, hi]
  suffices ∀ (qs : List (JsonDoc × Json)) (acc : List α),
      (qs.foldlM (fun s p => (g p.1).map (· :: s)) acc).map List.reverse =
        (optAll (qs.map (fun p => g p.1))).map (acc.reverse ++ ·) by
    simpa using this ps []
  intro qs acc
  induction qs generalizing acc with
  | nil => simp [optAll]
  | cons p qs ih =>
    cases e : g p.1 <;> simp [e, optAll, ih, Function.comp_def]

private theorem member_slices_aux {b : ByteArray} {i n fuel depth : Nat} {t : List UInt8} {xs}
    (hm : Members depth t xs) (h : slice ⟨b,i,n⟩ = t ++ [125]) (hf : n-i < fuel) :
    let j := Checker.Json.skipWs b n (n+1) i
    Checker.Json.byteAt b n j = 34 ∧
    ∃ ps : List ((JsonDoc × JsonDoc) × List Nat × Json), ps.map Prod.snd = xs ∧
      (∀ p ∈ ps, Holds p.1.1 (.str p.2.1) ∧ Holds p.1.2 p.2.2 ∧
        (slice p.1.2).length = p.1.2.stop - p.1.2.start) ∧
      ∀ {σ : Type} (f : σ → JsonDoc → JsonDoc → Option σ) (a : σ),
        Checker.Json.membersFold b n f fuel j a = ps.foldlM (fun s p => f s p.1.1 p.1.2) a := by
  induction fuel generalizing i t xs with
  | zero => omega
  | succ fuel ih =>
    cases hm with
    | one _ w k u l t z cs v hw hk hu hl hv hz
    | cons _ w k u l t z more cs v vs hw hk hu hl hv hz hm =>
      simp only [List.append_assoc, List.cons_append] at h
      have h₁ := reader_rest h
      have h₂ := reader_rest h₁
      have h₃ := reader_rest h₂
      obtain ⟨_,_,hc,h₄⟩ := reader_cons h₃
      have h₅ := reader_rest h₄
      have h₆ := reader_rest h₅
      obtain ⟨_,_,hsb,h₇⟩ := reader_cons (reader_rest h₆)
      obtain ⟨hb,he⟩ := reader_str (s := false) hk h₁ (by simp)
      have e₀ := reader_skip hw h (by obtain ⟨_,rfl,_⟩ := hk; rfl)
      have e₁ := reader_skip hu h₂ (by rfl)
      have e₂ := reader_skip hl h₄ (by obtain ⟨_,_,rfl,hv,_⟩ := reader_start hv; exact hv)
      have e₃ := reader_skip hz h₆ (by rfl)
      have ev := reader_value (s := false) (lim := n) hv h₅ (reader_separator hz (by simp))
        (by simp) (.inr (Nat.le_refl n))
      let j := i+w.length+k.length+u.length+1+l.length
      let doc : JsonDoc := ⟨b,j,j+t.length⟩
      let key : JsonDoc := ⟨b,i+w.length,i+w.length+k.length⟩
      have hd : Holds key (.str cs) ∧ Holds doc v ∧ (slice doc).length = doc.stop - doc.start := by
        unfold key doc j
        refine ⟨⟨0,?_⟩,⟨depth,?_⟩,?_⟩
        · rw [reader_slice h₁]; exact .str _ _ _ hk
        · rw [reader_slice h₅]; exact hv
        · rw [reader_slice h₅]; simp
      dsimp only
      rw [e₀]
      refine ⟨hb,?_⟩
      first
      | refine ⟨[((key,doc),cs,v)],rfl,by simpa using hd,?_⟩
        intro σ f a
        rw [Checker.Json.membersFold, ite_eq_left hb, he]
        dsimp only
        rw [e₁,hc,ite_eq_left rfl,e₂,Checker.Json.skipValue,ev]
        dsimp only
        rw [e₃,hsb,List.foldlM_cons]
        cases f a key doc <;> rfl
      | obtain ⟨_,ps,hps,hrel,hi⟩ := ih hm h₇ (by omega)
        refine ⟨((key,doc),cs,v)::ps,by simp [hps],List.forall_mem_cons.mpr ⟨hd,hrel⟩,?_⟩
        intro σ f a
        rw [Checker.Json.membersFold, ite_eq_left hb, he]
        dsimp only
        rw [e₁,hc,ite_eq_left rfl,e₂,Checker.Json.skipValue,ev]
        dsimp only
        rw [e₃,hsb,List.foldlM_cons]
        generalize f a key doc = q
        cases q with
        | none => rfl
        | some s => exact hi f s

private theorem member_slices {d : JsonDoc} {xs} (h : Holds d (.obj xs)) :
    ∃ ps : List ((JsonDoc × JsonDoc) × List Nat × Json), ps.map Prod.snd = xs ∧
      (∀ p ∈ ps, Holds p.1.1 (.str p.2.1) ∧ Holds p.1.2 p.2.2 ∧
        (slice p.1.2).length = p.1.2.stop - p.1.2.start) ∧
      ∀ {σ : Type} (f : σ → JsonDoc → JsonDoc → Option σ) (a : σ),
        d.foldMembers f a = ps.foldlM (fun s p => f s p.1.1 p.1.2) a := by
  obtain ⟨b,i,n⟩ := d
  obtain ⟨_, hv⟩ := h
  generalize he : slice ⟨b,i,n⟩ = t at hv
  cases hv with
  | emptyObj _ w hw =>
    obtain ⟨_,_,ha,ht⟩ := reader_cons he
    have hb := (reader_cons (reader_rest ht)).2.2.1
    refine ⟨[],rfl,by simp,?_⟩
    intro σ f a
    simp [JsonDoc.foldMembers, JsonDoc.byte0, ha, reader_skip hw ht (by rfl), hb]
  | obj _ _ _ hm =>
    obtain ⟨_,_,ha,ht⟩ := reader_cons he
    obtain ⟨hb,ps,hps,hrel,hi⟩ := member_slices_aux (fuel := n+1) hm ht (by omega)
    refine ⟨ps,hps,hrel,?_⟩
    intro σ f a
    simp only [JsonDoc.foldMembers, JsonDoc.byte0, ha, beq_self_eq_true, hb,
      show ((34 : UInt8) == 125) = false by rfl, Bool.false_eq_true, ↓reduceIte]
    exact hi f a

private theorem slice_strEq {d : JsonDoc} {v : Json} (h : Holds d v) (s : List UInt8) :
    d.strEq s = isStr v (s.map UInt8.toNat) := by
  rw [JsonDoc.strEq, slice_foldStr h]
  cases v <;> try rfl
  rename_i cs
  simp only [strOf, Option.bind_some, isStr]
  clear h
  induction cs generalizing s with
  | nil => cases s <;> rfl
  | cons c cs ih =>
    cases s with
    | nil => rfl
    | cons b bs =>
      by_cases e : b.toNat = c
      · subst c
        simpa using ih bs
      · simp [e, Ne.symm e]

private theorem member_field {d : JsonDoc} {xs} (h : Holds d (.obj xs)) (key : List UInt8) :
    Option.Rel (fun e v => Holds e v ∧ (slice e).length = e.stop - e.start)
      (d.field key) ((Json.obj xs).field (key.map UInt8.toNat)) := by
  obtain ⟨ps,rfl,hrel,hm⟩ := member_slices h
  rw [JsonDoc.field,hm]
  clear h hm
  suffices ∀ (a : Option JsonDoc) (b : Option Json),
      Option.Rel (fun e v => Holds e v ∧ (slice e).length = e.stop - e.start) a b →
      ∃ r, ps.foldlM (fun s p => some (if p.1.1.strEq key then some p.1.2 else s)) a = some r ∧
        Option.Rel (fun e v => Holds e v ∧ (slice e).length = e.stop - e.start) r
          (((Json.obj (ps.map Prod.snd)).field (key.map UInt8.toNat)).or b) by
    obtain ⟨r,hr,hv⟩ := this none none .none
    rw [hr]
    simpa using hv
  induction ps with
  | nil => exact fun a b hab => ⟨a,rfl,hab⟩
  | cons p ps ih =>
    intro a b hab
    obtain ⟨⟨hk,hv⟩,ht⟩ := List.forall_mem_cons.mp hrel
    simp only [List.foldlM_cons,Option.bind_eq_bind,Option.bind_some,slice_strEq hk,isStr]
    by_cases e : p.2.1 == key.map UInt8.toNat
    · obtain ⟨r,hr,hy⟩ := ih ht _ _ (.some hv)
      refine ⟨r,by simpa only [e, ↓reduceIte] using hr,?_⟩
      simpa only [Json.field, List.map_cons, List.reverse_cons, List.find?_append, List.find?_cons,
        e, ↓reduceIte, Option.map_or, Option.or_assoc, Option.map_some, Option.some_or] using hy
    · obtain ⟨r,hr,hy⟩ := ih ht _ _ hab
      refine ⟨r,by simpa only [ite_eq_right e] using hr,?_⟩
      simpa only [Json.field, List.map_cons, List.reverse_cons, List.find?_append, List.find?_cons,
        e, ↓reduceIte, List.find?_nil, Option.or_none] using hy

private theorem member_has {d : JsonDoc} {xs} (h : Holds d (.obj xs)) (k : List UInt8) :
    Ev.hasKey d k = xs.any (fun p => p.1 == k.map UInt8.toNat) := by
  have hr := member_field h k
  have eq : (d.field k).isSome = ((Json.obj xs).field (k.map UInt8.toNat)).isSome := by
    generalize d.field k = a, (Json.obj xs).field (k.map UInt8.toNat) = b at hr ⊢
    cases hr <;> rfl
  simpa [Ev.hasKey, Json.field, List.isSome_find?] using eq

private theorem member_allowed {d : JsonDoc} {xs} (h : Holds d (.obj xs))
    {k : JsonDoc} {cs} (hk : Holds k (.str cs)) (fs : List Ev.Fld) (acc : List (List UInt8)) :
    (Ev.allowedLoop d acc fs).any (fun a => k.strEq a) =
      ((fs.map (fun f => (f.camel.map UInt8.toNat, f.snake.map UInt8.toNat))).any
        (fun f => cs == f.1 || (cs == f.2 && !xs.any (fun p => p.1 == f.1))) ||
        acc.any (fun a => k.strEq a)) := by
  induction fs generalizing acc with
  | nil => simp [Ev.allowedLoop]
  | cons f fs ih =>
    rw [Ev.allowedLoop, ih, member_has h]
    split <;> rename_i e <;> simp [slice_strEq hk, isStr, e] <;> grind

private theorem member_keys {d : JsonDoc} {xs} (h : Holds d (.obj xs))
    (fs : List Ev.Fld) (gs : List FieldName)
    (e : fs.map (fun f => (f.camel.map UInt8.toNat, f.snake.map UInt8.toNat)) =
      gs.map (fun g => (codesOf g.camel, codesOf g.snake))) :
    Ev.keysOk d fs = keysOk gs xs := by
  obtain ⟨ps,rfl,hrel,hm⟩ := member_slices h
  simp only [Ev.keysOk]
  rw [hm]
  have hk (p) (hp : p ∈ ps) :
      (Ev.allowedLoop d [] fs).any (fun a => p.1.1.strEq a) =
      gs.any (fun g => p.2.1 == codesOf g.camel ||
        (p.2.1 == codesOf g.snake && !hasKey (ps.map Prod.snd) g.camel)) := by
    rw [member_allowed h (hrel p hp).1,e]
    simp [hasKey,Function.comp_def]
  clear h hm hrel
  simp only [keysOk, List.all_map, Function.comp_def]
  generalize ps.map Prod.snd = xs at hk ⊢
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hp,ht⟩ := List.forall_mem_cons.mp hk
    simp only [List.foldlM_cons, hp, List.all_cons]
    split <;> simp_all

private theorem member_value {d : JsonDoc} {xs} (h : Holds d (.obj xs))
    (f : Ev.Fld) (g : FieldName) (hc : f.camel.map UInt8.toNat = codesOf g.camel)
    (hs : f.snake.map UInt8.toNat = codesOf g.snake) :
    Option.Rel Holds (Ev.fieldVal d f) (fieldVal xs g) := by
  have aux (k : List UInt8) : Option.Rel Holds (d.field k)
      ((Json.obj xs).field (k.map UInt8.toNat)) := by
    have hr := member_field h k
    generalize d.field k = a, (Json.obj xs).field (k.map UInt8.toNat) = b at hr ⊢
    cases hr with
    | none => exact .none
    | some hx => exact .some hx.1
  have ha := aux f.camel
  have hb := aux f.snake
  have hh : (d.field f.camel).isSome = hasKey xs g.camel := by
    simpa only [hc,Ev.hasKey,hasKey] using member_has h f.camel
  rw [hc] at ha
  rw [hs] at hb
  rw [Ev.fieldVal, Ev.keyed, fieldVal, ← hh]
  cases e : d.field f.camel with
  | some x => rw [e] at ha; exact ha
  | none =>
    cases e' : d.field f.snake with
    | some x => rw [e'] at hb; exact hb
    | none => rw [e'] at hb; exact hb

private theorem member_req {d : JsonDoc} {xs} (h : Holds d (.obj xs))
    (f : Ev.Fld) (g : FieldName) (hc : f.camel.map UInt8.toNat = codesOf g.camel)
    (hs : f.snake.map UInt8.toNat = codesOf g.snake)
    {α : Type} {r : JsonDoc → Option α} {s : Json → Option α}
    (he : ∀ {e v}, Holds e v → r e = s v) :
    Ev.req d f r = (fieldVal xs g).bind s := by
  have hr := member_value h f g hc hs
  unfold Ev.req
  generalize Ev.fieldVal d f = a, fieldVal xs g = b at hr ⊢
  cases hr with
  | none => rfl
  | some hv => exact he hv

private theorem member_test {d : JsonDoc} {xs} (h : Holds d (.obj xs))
    (f : Ev.Fld) (g : FieldName) (hc : f.camel.map UInt8.toNat = codesOf g.camel)
    (hs : f.snake.map UInt8.toNat = codesOf g.snake)
    {r : JsonDoc → Bool} {s : Json → Bool}
    (he : ∀ {e v}, Holds e v → r e = s v) :
    Ev.reqOk d f r = (fieldVal xs g).any s := by
  have hr := member_value h f g hc hs
  unfold Ev.reqOk
  generalize Ev.fieldVal d f = a, fieldVal xs g = b at hr ⊢
  cases hr with
  | none => rfl
  | some hv => exact he hv

private theorem member_opt {d : JsonDoc} {xs} (h : Holds d (.obj xs))
    (f : Ev.Fld) (g : FieldName) (hc : f.camel.map UInt8.toNat = codesOf g.camel)
    (hs : f.snake.map UInt8.toNat = codesOf g.snake)
    {α : Type} {r : JsonDoc → Option α} {s : Json → Option α}
    (he : ∀ {e v}, Holds e v → r e = s v) :
    Ev.optField d f r = optField xs g s := by
  have hr := member_value h f g hc hs
  unfold Ev.optField optField
  generalize Ev.fieldVal d f = a, fieldVal xs g = b at hr ⊢
  cases hr with
  | none => rfl
  | some hv =>
    rename_i _ v
    dsimp only
    rw [(slice_kinds hv).2.2.2.1,he hv]
    cases v <;> try rfl
    all_goals dsimp only [Bool.false_eq_true, ↓reduceIte]; split <;> simp_all

private theorem member_fixed {d : JsonDoc} {xs} (h : Holds d (.obj xs))
    (f : Ev.Fld) (g : FieldName) (hc : f.camel.map UInt8.toNat = codesOf g.camel)
    (hs : f.snake.map UInt8.toNat = codesOf g.snake) (t : List UInt8) (u : String)
    (ht : t.map UInt8.toNat = codesOf u) :
    Ev.fixedOk d f t = fixedOk xs g u := by
  have hr := member_value h f g hc hs
  unfold Ev.fixedOk fixedOk
  generalize Ev.fieldVal d f = a, fieldVal xs g = b at hr ⊢
  cases hr with
  | none => rfl
  | some hv => rw [← ht]; exact slice_strEq hv t

private theorem bounded_str {d : JsonDoc} {v : Json} (h : Holds d v) (n : Nat) :
    Ev.strMax d n = (strOf v).bind (fun cs => if cs.length ≤ n then some cs else none) := by
  unfold Ev.strMax
  rw [slice_foldStr h]
  cases v <;> try rfl
  rename_i cs
  have aux (xs acc : List Nat) (k : Nat) (hk : k ≤ n) :
      xs.foldlM (fun (st : List Nat × Nat) c =>
        if st.2 < n then some (c :: st.1, st.2 + 1) else none) (acc,k) =
      if k + xs.length ≤ n then some (xs.reverse ++ acc, k + xs.length) else none := by
    induction xs generalizing k acc with
    | nil => simp [hk]
    | cons c xs ih =>
      by_cases lt : k < n
      · simp [lt, ih _ _ lt, Nat.add_assoc, Nat.add_comm 1]
      · simp [lt, show ¬ k + (xs.length + 1) ≤ n by omega]
  simp only [strOf,Option.bind_some,aux cs [] 0 (Nat.zero_le _),Nat.zero_add,List.append_nil]
  by_cases hl : cs.length ≤ n <;> simp [hl]

private theorem ev_pairs (cs : List Nat) (acc : List UInt8) :
    Ev.hexPairs acc cs = acc.reverse ++ hexBytesOf cs := by
  induction cs, acc using hexCodesBytesLoop.induct with
  | case1 a b cs acc ih =>
    rw [Ev.hexPairs, hexBytesOf, List.append_cons]
    exact (ih.trans (by simp; rfl))
  | case2 cs acc h =>
    rw [Ev.hexPairs.eq_2 _ _ h, hexBytesOf.eq_2 _ h, List.append_nil]

private theorem ev_hex32 {d : JsonDoc} {v : Json} (h : Holds d v) : Ev.hex32 d = hex32Text v := by
  rw [Ev.hex32, bounded_str h, hex32Text]
  cases strOf v with
  | none => rfl
  | some cs =>
    by_cases e : cs.length = 64
    · simp [e, ev_pairs, show Ev.isHexLowerC = isHexLower from rfl]
    · by_cases he : cs.length ≤ 64 <;> simp [he,e]

private theorem ev_eth {d : JsonDoc} {v : Json} (h : Holds d v) : Ev.ethHash d = ethHashText v := by
  rw [Ev.ethHash, bounded_str h, ethHashText]
  cases strOf v with
  | none => rfl
  | some cs =>
    by_cases he : cs.length ≤ 66
    · simp only [Option.bind_some,ite_eq_left he,Bool.and_eq_true,beq_iff_eq,ev_pairs,List.reverse_nil,
        List.nil_append, show Ev.isHexLowerC = isHexLower from rfl]
      rfl
    · simp only [Option.bind_some,ite_eq_right he]
      symm
      split <;> try rfl
      split <;> first | rfl | simp_all <;> omega

private theorem ev_address {d : JsonDoc} {v : Json} (h : Holds d v) : Ev.address d = addressText v := by
  rw [Ev.address, bounded_str h, addressText]
  cases strOf v with
  | none => rfl
  | some cs =>
    by_cases he : cs.length ≤ 42
    · simp only [Option.bind_some,ite_eq_left he,Bool.and_eq_true,beq_iff_eq]
      rfl
    · simp only [Option.bind_some,ite_eq_right he]
      symm
      split <;> try rfl
      split <;> first | rfl | simp_all <;> omega

private theorem ev_raw {d : JsonDoc} {v : Json} (h : Holds d v) : Ev.raw d = rawText v := by
  rw [Ev.raw, bounded_str h, rawText]
  cases strOf v with
  | none => rfl
  | some cs =>
    by_cases he : cs.length ≤ 1024 <;> simp only [Option.bind_some,he,↓reduceIte] <;> symm
    · split
      next eq =>
        cases eq
        simp at he
        simp [he,show Ev.isHexLowerC = isHexLower from rfl,show Ev.asciiOf = asciiOf from rfl]
      next => grind
    · split <;> try rfl
      split <;> first | rfl | simp_all <;> omega

private theorem ev_name {d : JsonDoc} {v : Json} (h : Holds d v) : Ev.nameOk d = nameOk v := by
  rw [Ev.nameOk, bounded_str h, nameOk]
  cases strOf v with
  | none => rfl
  | some cs =>
    by_cases he : cs.length ≤ 40 <;> simp [he]
    cases cs <;> simp

private theorem date_bound {cs : List Nat} {t} (h : timeOf cs = some t) :
    cs.length ≤ Time.dateMax + 1 := by
  unfold timeOf at h
  split at h <;> try contradiction
  rename_i rest
  split at h <;> try contradiction
  dsimp only at h
  simp only [List.length_cons,Time.dateMax]
  split at h <;> try contradiction
  · rename_i r
    dsimp only at h
    split at h <;> try contradiction
    case h_2 => rename_i e; exact (e _ rfl).elim
    rename_i eq
    cases eq
    dsimp only at h
    split at h <;> try contradiction
    rename_i hc
    have hf := hc.2.2.2.2.2.2.2.2
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hf
    have hl := congrArg List.length (List.takeWhile_append_dropWhile
      (l := r) (p := fun c => (digitN c).isSome))
    rw [List.length_append] at hl
    rw [List.length_cons]
    split at h <;> try contradiction
    all_goals rename_i e; rw [e] at hl; simp at hl; omega
  · dsimp only at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    all_goals simp

private theorem ev_date {d : JsonDoc} {v : Json} (h : Holds d v) : Ev.date d = dateText v := by
  rw [Ev.date, bounded_str h, dateText]
  cases strOf v with
  | none => rfl
  | some cs =>
    by_cases le : cs.length ≤ Time.dateMax + 1
    · simp only [Option.bind_some,ite_eq_left le]
      rfl
    · simp only [Option.bind_some,ite_eq_right le]
      cases e : timeOf cs with
      | none => rfl
      | some t => exact (le (date_bound e)).elim

private theorem ev_digits (cs : List Nat) (acc : List UInt8) :
    cs.foldlM (fun s c => if Ev.isDigitC c then some (UInt8.ofNat c :: s) else none) acc =
    if cs.all isDigitC then some ((asciiOf cs).reverse ++ acc) else none := by
  rw [show Ev.isDigitC = isDigitC from rfl]
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    by_cases hc : isDigitC c = true <;>
      simp [hc,ih,asciiOf]

private theorem ev_quantity {d : JsonDoc} {v : Json} (h : Holds d v) :
    Ev.quantity d = quantityText v := by
  rw [Ev.quantity,slice_foldStr h,quantityText]
  cases strOf v with
  | none => rfl
  | some cs =>
    simp only [Option.bind_some,ev_digits,List.append_nil]
    by_cases ha : cs.all isDigitC = true
    · simp only [ha,and_true]
      cases cs with
      | nil => rfl
      | cons c cs =>
        have hc : isDigitC c = true := (List.all_eq_true.mp ha _ (by simp))
        simp only [isDigitC,Bool.and_eq_true,decide_eq_true_eq] at hc
        by_cases e : c = 48
        · subst c; cases cs <;> simp [asciiOf]
        have hn : UInt8.ofNat c ≠ 48 := by
          intro eq
          have h₁ := congrArg UInt8.toNat eq
          change c % 256 = 48 at h₁
          rw [Nat.mod_eq_of_lt (by omega)] at h₁
          contradiction
        have h₁ : 49 ≤ c := by omega
        simp [e,h₁,hc.2,asciiOf]
        split <;> grind
    · have h₀ : cs ≠ [48] := by rintro rfl; exact ha (by decide)
      simp [ha,h₀]

private theorem ev_kind {d : JsonDoc} {v : Json} (h : Holds d v) :
    Ev.kindOf d = kindOf v := by
  simp only [Ev.kindOf,slice_strEq h]
  rfl

private theorem ev_outcome {d : JsonDoc} {v : Json} (h : Holds d v) :
    Ev.outcomeOk d = [codesOf "replaced", codesOf "failed", codesOf "pending",
      codesOf "unknown"].any (fun s => isStr v s) := by
  simp only [Ev.outcomeOk,slice_strEq h,List.any_cons,List.any_nil,Bool.or_false,Bool.or_assoc]
  rfl

private theorem ev_providers {d : JsonDoc} {v : Json} (h : Holds d v) :
    Ev.providersOk d = (match (generalizing := false) v with
      | .arr ps => 1 ≤ ps.length && ps.length ≤ 4 && ps.all (fun p => (strOf p).isSome)
      | _ => false) := by
  unfold Ev.providersOk
  cases v
  case arr xs =>
    have ha : d.isArray = true := (slice_kinds h).2.1
    obtain ⟨ps,rfl,hrel,hf⟩ := slice_items h
    rw [hf,ha]
    clear hf h
    have aux (qs : List (JsonDoc × Json)) (ht : ∀ p ∈ qs, Holds p.1 p.2) (n : Nat) (hn : n ≤ 4) :
        qs.foldlM (fun (m : Nat) p => if p.1.isString && m < 4 then some (m+1) else none) n =
          if n + qs.length ≤ 4 ∧ qs.all (fun p => (strOf p.2).isSome) then some (n+qs.length)
          else none := by
      induction qs generalizing n with
      | nil => simp [hn]
      | cons p qs ih =>
        obtain ⟨hp,ht⟩ := List.forall_mem_cons.mp ht
        rw [List.foldlM_cons]
        by_cases lt : n < 4
        · simp only [(slice_kinds hp).1,decide_eq_true lt,Bool.and_true,List.all_cons,
            List.length_cons, show n + (qs.length + 1) = n+1+qs.length by omega]
          cases (strOf p.2).isSome <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true,
            and_false, ↓reduceIte, Option.bind_eq_bind, Option.bind_none, Option.bind_some, ih ht _ lt]
        · simp [lt,show ¬n + (qs.length + 1) ≤ 4 by omega]
    rw [aux ps hrel 0 (by decide)]
    simp only [Nat.zero_add,List.length_map,List.all_map,Function.comp_def]
    by_cases hl : ps.length ≤ 4 <;>
      by_cases he : ps.all (fun p => (strOf p.2).isSome) <;> simp [hl,he]
  all_goals
    have hn : d.isArray = false := (slice_kinds h).2.1
    unfold JsonDoc.isArray at hn
    simp [JsonDoc.foldItems,hn]

private theorem ev_network {d : JsonDoc} {v : Json} (h : Holds d v) :
    Ev.networkOf d = networkOf v := by
  cases v <;> simp only [Ev.networkOf, (slice_kinds h).2.2.1, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte] <;> try rfl
  simp only [networkOf, Bool.and_eq_true,
    member_keys h Ev.networkFields [.one "name",⟨"chainId","chain_id"⟩,⟨"genesisHash","genesis_hash"⟩] rfl,
    member_test h Ev.fName (.one "name") rfl rfl ev_name,
    member_req h Ev.fChainId ⟨"chainId","chain_id"⟩ rfl rfl ev_quantity,
    member_opt h Ev.fGenesisHash ⟨"genesisHash","genesis_hash"⟩ rfl rfl ev_eth]
  rfl

private theorem ev_signedTx {d : JsonDoc} {v : Json} (h : Holds d v) :
    Ev.signedTxOf d = signedTxOf v := by
  cases v <;> simp only [Ev.signedTxOf, (slice_kinds h).2.2.1, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte] <;> try rfl
  simp only [signedTxOf, Bool.and_eq_true,
    member_keys h Ev.txFields [.one "raw",.one "hash",.one "sender",.one "nonce"] rfl,
    member_req h Ev.fRaw (.one "raw") rfl rfl ev_raw,
    member_req h Ev.fHash (.one "hash") rfl rfl ev_eth,
    member_req h Ev.fSender (.one "sender") rfl rfl ev_address,
    member_req h Ev.fNonce (.one "nonce") rfl rfl ev_quantity]
  rfl

private theorem ev_inclusion {d : JsonDoc} {v : Json} (h : Holds d v) :
    Ev.inclusionOf d = inclusionOf v := by
  cases v <;> simp only [Ev.inclusionOf, (slice_kinds h).2.2.1, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte] <;> try rfl
  simp only [inclusionOf, Bool.and_eq_true, and_assoc,
    member_keys h Ev.inclusionFields [⟨"blockNumber","block_number"⟩,⟨"blockHash","block_hash"⟩,
      ⟨"transactionIndex","transaction_index"⟩,⟨"blockTime","block_time"⟩,⟨"gasUsed","gas_used"⟩,
      ⟨"effectiveGasPrice","effective_gas_price"⟩] rfl,
    member_req h Ev.fBlockNumber ⟨"blockNumber","block_number"⟩ rfl rfl ev_quantity,
    member_req h Ev.fBlockHash ⟨"blockHash","block_hash"⟩ rfl rfl ev_eth,
    member_req h Ev.fTransactionIndex ⟨"transactionIndex","transaction_index"⟩ rfl rfl ev_quantity,
    member_req h Ev.fBlockTime ⟨"blockTime","block_time"⟩ rfl rfl ev_date,
    member_req h Ev.fGasUsed ⟨"gasUsed","gas_used"⟩ rfl rfl ev_quantity,
    member_req h Ev.fEffectiveGasPrice ⟨"effectiveGasPrice","effective_gas_price"⟩ rfl rfl ev_quantity]
  rfl

private theorem ev_finality {d : JsonDoc} {v : Json} (h : Holds d v) :
    Ev.finalityOf d = if finalityOk v then some () else none := by
  unfold Ev.finalityOf
  cases v <;> simp only [Ev.finalityOk, (slice_kinds h).2.2.1, Bool.false_and, Bool.true_and] <;> try rfl
  rename_i xs
  rw [finalityOk,
    member_keys h Ev.finalityFields [⟨"finalizedBlockNumber","finalized_block_number"⟩,
      ⟨"finalizedBlockHash","finalized_block_hash"⟩,⟨"checkedAt","checked_at"⟩,.one "providers"] rfl,
    member_req h Ev.fFinalizedBlockNumber ⟨"finalizedBlockNumber","finalized_block_number"⟩ rfl rfl ev_quantity,
    member_req h Ev.fFinalizedBlockHash ⟨"finalizedBlockHash","finalized_block_hash"⟩ rfl rfl ev_eth,
    member_req h Ev.fCheckedAt ⟨"checkedAt","checked_at"⟩ rfl rfl ev_date]
  have hr := member_value h Ev.fProviders (.one "providers") rfl rfl
  unfold Ev.reqOk
  generalize Ev.fieldVal d Ev.fProviders = a, fieldVal xs (.one "providers") = b at hr ⊢
  cases hr with
  | none => rfl
  | some hx =>
    dsimp only
    simp only [ev_providers hx]
    rename_i _ x
    cases x <;> rfl

private theorem ev_attempt {d : JsonDoc} {v : Json} (h : Holds d v) :
    Ev.attemptOf d = attemptOf v := by
  cases v <;> simp only [Ev.attemptOf, (slice_kinds h).2.2.1, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte] <;> try rfl
  simp only [attemptOf, Bool.and_eq_true,
    member_keys h Ev.attemptFields [.one "transaction",.one "outcome"] rfl,
    member_req h Ev.fTransaction (.one "transaction") rfl rfl ev_signedTx,
    member_test h Ev.fOutcome (.one "outcome") rfl rfl
      (s := fun v => [codesOf "replaced", codesOf "failed", codesOf "pending",
        codesOf "unknown"].any (fun s => isStr v s)) ev_outcome]
  split <;> try rfl
  split <;> rename_i e <;> rw [e] <;> rfl

private theorem ev_attempts {d : JsonDoc} {xs} (h : Holds d (.obj xs)) :
    Ev.attemptsOf d = (match fieldVal xs ⟨"otherAttempts","other_attempts"⟩ with
      | none => some []
      | some (.arr ts) => optAll (ts.map attemptOf)
      | some _ => none) := by
  have hr := member_value h Ev.fOtherAttempts ⟨"otherAttempts","other_attempts"⟩ rfl rfl
  unfold Ev.attemptsOf
  generalize Ev.fieldVal d Ev.fOtherAttempts = a,
    fieldVal xs ⟨"otherAttempts","other_attempts"⟩ = b at hr ⊢
  cases hr with
  | none => rfl
  | some hv =>
    rename_i _ v
    cases v <;> simp only [(slice_kinds hv).2.1, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨ps,rfl,hr,_,hm⟩ := slice_mapItems hv
    rw [hm,List.map_map]
    exact congrArg optAll (List.map_congr_left fun p hp => ev_attempt (hr p hp))

private theorem ev_camel {d : JsonDoc} {xs} (h : Holds d (.obj xs)) :
    Ev.camelBlockNumber d = (match fieldVal xs (.one "inclusion") with
      | some (.obj ys) => hasKey ys "blockNumber"
      | _ => false) := by
  have hr := member_value h Ev.fInclusion (.one "inclusion") rfl rfl
  unfold Ev.camelBlockNumber
  generalize Ev.fieldVal d Ev.fInclusion = a, fieldVal xs (.one "inclusion") = b at hr ⊢
  cases hr with
  | none => rfl
  | some hv =>
    rename_i _ v
    cases v <;> simp only [(slice_kinds hv).2.2.1, Bool.false_and, Bool.true_and]
    exact member_has hv _

private theorem ev_complete (k : PackageKind) (t i f : Bool) :
    kindMatchesContent k t i f = true ↔
    (k = .evidence ↔ (t && i && f) = true) ∧ (k = .evidenceBeforeFinality → t ∧ i) := by
  cases k <;> cases t <;> cases i <;> cases f <;> decide

private theorem ev_evidence {d : JsonDoc} {v : Json} (h : Holds d v) :
    Ev.evidenceOf d = evidenceOf v := by
  cases v <;> simp only [Ev.evidenceOf, (slice_kinds h).2.2.1, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte] <;> try rfl
  rename_i xs
  have hc : Ev.hasKey d Ev.fPackageKind.camel = hasKey xs "packageKind" := member_has h _
  simp only [evidenceOf, Bool.and_eq_true, and_assoc,
    member_keys h Ev.receiptFields receiptFields rfl,
    member_fixed h Ev.fProtocol (.one "protocol") rfl rfl Ev.tProtocol "baif-timestamp-ethereum-v1" rfl,
    member_fixed h Ev.fCommitmentDomain ⟨"commitmentDomain","commitment_domain"⟩ rfl rfl
      Ev.tDomain "424149462d54494d455354414d502f636f6d6d69746d656e742f763100" rfl,
    member_req h Ev.fGeneratedAt ⟨"generatedAt","generated_at"⟩ rfl rfl ev_date,
    member_req h Ev.fPackageKind ⟨"packageKind","package_kind"⟩ rfl rfl ev_kind,
    member_req h Ev.fDocumentSha256 ⟨"documentSha256","document_sha256"⟩ rfl rfl ev_hex32,
    member_req h Ev.fOpening (.one "opening") rfl rfl ev_hex32,
    member_req h Ev.fCommitment (.one "commitment") rfl rfl ev_hex32,
    member_req h Ev.fNetwork (.one "network") rfl rfl ev_network,
    member_opt h Ev.fTransaction (.one "transaction") rfl rfl ev_signedTx,
    member_opt h Ev.fInclusion (.one "inclusion") rfl rfl ev_inclusion,
    member_opt h Ev.fFinality (.one "finality") rfl rfl
      (s := fun v => if finalityOk v then some () else none) ev_finality,
    ev_attempts h,ev_complete,hc,ev_camel h]
  rfl

/-- **evidence_spec** . On the file's JSON value,
`validateEvidence` accepts exactly what `evidenceOf` accepts, and gives its `Evidence`; it
answers a location exactly when `evidenceOf` refuses. Which location (pydantic's order of errors)
is tested, not stated (T4b). -/
theorem evidence_spec {j : JsonDoc} {v : Json} (h : Holds j v) :
    (∀ e, validateEvidence j = .ok e ↔ evidenceOf v = some e) ∧
    ((∃ loc, validateEvidence j = .error loc) ↔ evidenceOf v = none) := by
  rw [validateEvidence,ev_evidence h]
  cases evidenceOf v <;> cases Ev.receiptWhere j <;> simp

private theorem exact_bytes {d : JsonDoc} (hl : (slice d).length = d.stop - d.start) :
    d.toBytes = slice d := by
  obtain ⟨b,i,n⟩ := d
  have aux (bs : List UInt8) (j : Nat) (he : slice ⟨b,j,n⟩ = bs) (acc : List UInt8) :
      Checker.Json.bytesLoop b n bs.length j acc = acc.reverse ++ bs := by
    induction bs generalizing j acc with
    | nil => simp [Checker.Json.bytesLoop]
    | cons a bs ih =>
      obtain ⟨hj,hb,ha,ht⟩ := reader_cons he
      rw [Checker.Json.byteAt,ite_eq_left hj,dite_eq_left hb] at ha
      rw [List.length_cons,Checker.Json.bytesLoop,ite_eq_left hj,dite_eq_left hb,ha,
        ih _ ht,List.reverse_cons,List.append_assoc]
      rfl
  unfold JsonDoc.toBytes
  rw [← hl]
  exact aux _ i rfl []

private theorem signer_number {d : JsonDoc} {v : Json} (h : Holds d v)
    (hl : (slice d).length = d.stop - d.start) (t : List UInt8) : Ev.isNum d t = isNum v t := by
  cases v <;> simp only [Ev.isNum,JsonDoc.numText?,(slice_kinds h).2.2.2.2,
    Bool.false_and, Bool.true_and, ↓reduceIte,isNum]
  rename_i u
  have he : slice d = u := by
    obtain ⟨_,hv⟩ := h
    generalize e : slice d = s at hv
    cases hv
    rfl
  rw [exact_bytes hl,← hl,he]
  by_cases e : u = t <;> simp [e]

private theorem signer_id {d : JsonDoc} {xs} (h : Holds d (.obj xs)) (cid : List UInt8) :
    (match d.field Ev.kChainId with
     | some x => Ev.chainIdMatches x cid
     | none => false) =
      ((Json.obj xs).field (codesOf "chainId")).any (fun x => chainIdMatches x cid) := by
  have hr := member_field h Ev.kChainId
  rw [show Ev.kChainId.map UInt8.toNat = codesOf "chainId" from rfl] at hr
  generalize d.field Ev.kChainId = a, (Json.obj xs).field (codesOf "chainId") = b at hr ⊢
  cases hr with
  | none => rfl
  | some hx =>
    simp only [Ev.chainIdMatches, slice_strEq hx.1, signer_number hx.1 hx.2]
    rfl

private theorem signer_address {d : JsonDoc} {cs} (h : Holds d (.str cs)) (s : List UInt8) :
    Ev.sameAddress d s = (cs.map lowerC == s.map (fun b => lowerC b.toNat)) := by
  rw [Ev.sameAddress,slice_foldStr h]
  simp only [strOf,Option.bind_some,show Cli.lowerC = lowerC from rfl]
  clear h
  induction cs generalizing s with
  | nil => cases s <;> rfl
  | cons c cs ih =>
    cases s with
    | nil => rfl
    | cons b bs =>
      by_cases e : lowerC c = lowerC b.toNat
      · simpa [e] using ih bs
      · simp [e]

private theorem signer_one {d : JsonDoc} {v : Json} (h : Holds d v) (sender : List UInt8) :
    signerEntry sender v = (match Ev.signerEntry sender d with
      | some o => .ok o
      | none => .error .signersShape) := by
  cases v <;> simp only [Ev.signerEntry, (slice_kinds h).2.2.1, Bool.false_eq_true,
    ↓reduceIte] <;> try rfl
  rename_i xs
  rw [signerEntry]
  have hr := member_field h Ev.kAddress
  rw [show Ev.kAddress.map UInt8.toNat = codesOf "address" from rfl] at hr
  generalize d.field Ev.kAddress = a, (Json.obj xs).field (codesOf "address") = b at hr ⊢
  cases hr with
  | none => rfl
  | some hv =>
    rename_i e v
    cases v <;> simp only [(slice_kinds hv.1).1, strOf, Option.isSome, Bool.false_eq_true,
      ↓reduceIte] <;> try rfl
    simp only [signer_address hv.1 sender]
    split <;> try rfl
    have ht := member_field h Ev.kActiveFrom
    rw [show Ev.kActiveFrom.map UInt8.toNat = codesOf "activeFrom" from rfl] at ht
    generalize d.field Ev.kActiveFrom = a, (Json.obj xs).field (codesOf "activeFrom") = b at ht ⊢
    cases ht with
    | none => rfl
    | some hx =>
      rename_i _ x
      cases x <;> simp only [ev_date hx.1,dateText,strOf,Option.bind_none,Option.bind_some] <;> try rfl
      rename_i cs
      cases timeOf cs <;> rfl

private theorem signer_list {d : JsonDoc} {xs} (h : Holds d (.arr xs)) (sender : List UInt8) :
    (match d.foldItems (fun (acc : List StatedTime) x =>
        match Ev.signerEntry sender x with
        | some (some t) => some (t :: acc)
        | some none => some acc
        | none => none) [] with
     | some acc => Except.ok (some acc.reverse)
     | none => .error Refusal.signersShape) = (signerEntries sender xs).map some := by
  obtain ⟨ps,rfl,hrel,hf⟩ := slice_items h
  rw [hf]
  clear hf h
  suffices ∀ (acc : List StatedTime),
      (match ps.foldlM (fun (a : List StatedTime) p =>
          match Ev.signerEntry sender p.1 with
          | some (some t) => some (t :: a)
          | some none => some a
          | none => none) acc with
       | some ts => Except.ok (some ts.reverse)
       | none => .error Refusal.signersShape) =
      (signerEntries sender (ps.map Prod.snd)).map (fun ts => some (acc.reverse ++ ts)) by
    simpa using this []
  induction ps with
  | nil => intro acc; simp [signerEntries,Except.map]
  | cons p ps ih =>
    intro acc
    obtain ⟨hp,ht⟩ := List.forall_mem_cons.mp hrel
    rw [List.map_cons,signerEntries,signer_one hp,List.foldlM_cons]
    cases e : Ev.signerEntry sender p.1 with
    | none => rfl
    | some o =>
      cases o with
      | none => exact ih ht acc
      | some t =>
        have he := ih ht (t::acc)
        simp only [List.reverse_cons, List.append_assoc] at he
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        refine he.trans ?_
        cases signerEntries sender (ps.map Prod.snd) <;> rfl

private theorem signer_history {d : JsonDoc} {xs} (h : Holds d (.obj xs)) (sender : List UInt8) :
    (match d.field Ev.kSigners with
    | none => Except.ok (some [])
    | some ds =>
      if ds.isArray then
        match ds.foldItems (fun (acc : List StatedTime) x =>
            match Ev.signerEntry sender x with
            | some (some t) => some (t :: acc)
            | some none => some acc
            | none => none) [] with
        | some acc => .ok (some acc.reverse)
        | none => .error Refusal.signersShape
      else if Ev.emptyObject ds || Ev.emptyString ds then .ok (some [])
      else .error .signersShape) =
    (match (Json.obj xs).field (codesOf "signers") with
    | none => .ok (some [])
    | some (.arr ys) => (signerEntries sender ys).map some
    | some (.obj []) => .ok (some [])
    | some (.str []) => .ok (some [])
    | some _ => .error .signersShape) := by
  have hr := member_field h Ev.kSigners
  rw [show Ev.kSigners.map UInt8.toNat = codesOf "signers" from rfl] at hr
  generalize d.field Ev.kSigners = a, (Json.obj xs).field (codesOf "signers") = b at hr ⊢
  cases hr with
  | none => rfl
  | some hx =>
    rename_i e v
    cases v <;> simp only [(slice_kinds hx.1).2.1, Bool.false_eq_true, ↓reduceIte,
      Ev.emptyObject,Ev.emptyString,(slice_kinds hx.1).1,(slice_kinds hx.1).2.2.1,
      strOf,Option.isSome,Bool.true_and,Bool.false_and,Bool.false_or,Bool.or_false] <;> try rfl
    case arr => exact signer_list hx.1 sender
    case str cs =>
      rw [slice_foldStr hx.1]
      cases cs <;> rfl
    case obj ys =>
      obtain ⟨ps,rfl,_,hm⟩ := member_slices hx.1
      rw [hm]
      cases ps <;> rfl

theorem signers_spec {j : JsonDoc} {v : Json} (h : Holds j v) (cid sender : List UInt8) :
    signerStarts j cid sender = signerStartsOf v cid sender := by
  cases v <;> simp only [signerStarts,(slice_kinds h).2.2.1,(slice_kinds h).2.2.2.1,
    Bool.false_eq_true, ↓reduceIte] <;> try rfl
  rename_i xs
  rw [signerStartsOf]
  have hr := member_field h Ev.kNetwork
  rw [show Ev.kNetwork.map UInt8.toNat = codesOf "network" from rfl] at hr
  generalize j.field Ev.kNetwork = a, (Json.obj xs).field (codesOf "network") = b at hr ⊢
  cases hr with
  | none => rfl
  | some hn =>
    rename_i n v
    cases v <;> simp only [(slice_kinds hn.1).2.2.1, Bool.false_eq_true, ↓reduceIte] <;> try rfl
    have he := signer_id hn.1 cid
    generalize n.field Ev.kChainId = a at he ⊢
    cases a <;> dsimp only at he ⊢
    · rw [← he]; rfl
    · simp only [← he]
      split <;> first | rfl | exact signer_history h sender

private theorem r9_answer {qs : List Question} {as : List Answer} {k : Nat} {ds : List JsonDoc}
    (h : askAll qs as k = .all ds) (i : Nat) (d : JsonDoc) (hd : ds[i]? = some d) :
    as[i]? = some (.result d) := by
  induction qs generalizing as k ds i with
  | nil =>
    rw [askAll] at h
    cases h
    simp at hd
  | cons q qs ih =>
    rcases as with _ | ⟨a | _ | _, as⟩ <;> try contradiction
    simp only [askAll] at h
    split at h <;> try contradiction
    cases ht : askAll qs as (k+1) with
    | all ts =>
      rw [ht] at h
      cases h
      cases i with
      | zero =>
        have he : a = d := Option.some.inj hd
        rw [he]; rfl
      | succ i => exact ih ht i hd
    | _ => rw [ht] at h; contradiction

private theorem r9_passed {env : FreshEnv} {ans : List Answer} {ps : List Question} {blk : Block}
    {d0 d1 d2 d3 : JsonDoc}
    (ha : askAll (freshFour env) (ans.drop ps.length) 0 = .all [d0,d1,d2,d3])
    (hx : freshTests env (blockOrNull d0) (receiptOrNull d1) (blockOrNull d2) (blockOrNull d3) =
      .valid blk) :
    FreshPassed (ps ++ freshFour env) ans ps.length env.txHash env.number env.blockHash env.index blk := by
  have get (i : Nat) (d : JsonDoc) (hd : [d0,d1,d2,d3][i]? = some d) :
      ans[ps.length + i]? = some (.result d) := by
    rw [← List.getElem?_drop]
    exact r9_answer ha i d hd
  have block {d : JsonDoc} {b : Block} (h : blockOrNull d = some b) : readBlock d = .ok b := by
    unfold blockOrNull at h
    split at h <;> first | contradiction | cases h; assumption
  have receipt {d : JsonDoc} {r : Receipt} (h : receiptOrNull d = some r) : readReceipt d = .ok r := by
    unfold receiptOrNull at h
    split at h <;> first | contradiction | cases h; assumption
  unfold freshTests at hx
  split at hx <;> try contradiction
  rename_i b a t hb ha' ht
  split at hx <;> try contradiction
  rename_i r hr
  split at hx <;> try contradiction
  split at hx <;> try contradiction
  rename_i hc
  split at hx
  · split at hx <;> contradiction
  rename_i hn
  split at hx <;> try contradiction
  rename_i hn'
  split at hx <;> try contradiction
  rename_i hids
  split at hx <;> try contradiction
  split at hx <;> try contradiction
  rename_i hok
  cases hx
  refine ⟨d0,d1,d2,d3,b,r,a,List.drop_left, get 0 _ rfl, block hb, get 1 _ rfl, receipt hr,
    get 2 _ rfl, block ht, get 3 _ rfl, block ha', ?_, ?_, Nat.le_of_not_gt hn,
    Nat.le_of_not_gt hn', ?_, ?_, hok⟩
  · have bound : b.number ≤ a.number + 1 := Nat.le_of_not_gt fun hlt => hc (.inl hlt)
    omega
  · intro he
    exact Eq.symm (Decidable.byContradiction fun hne => hc (.inr ⟨he.symm,hne⟩))
  · exact Decidable.byContradiction fun hne => hids (.inl hne)
  · exact Decidable.byContradiction fun hne => hids (.inr hne)

private theorem r9_fresh_valid {env : FreshEnv} {ans : List Answer} {pre qs : List Question}
    {blk : Block} {w : Nat}
    (h : freshCheckRun env (ans.drop pre.length) = .done (.valid blk) qs w) :
    ∃ p ck, (pre ++ qs).length = p + 4 ∧
      FreshPassed (pre ++ qs) ans p env.txHash env.number env.blockHash env.index blk ∧
      Transaction.check env.raw env.chainId env.sender (some env.expected) = .ok ck ∧ ck.hash = env.txHash := by
  rw [fresh_spec] at h
  unfold freshOf at h
  split at h <;> try solve | cases h
  rename_i ck hc
  split at h <;> try solve | cases h
  rename_i hh
  split at h <;> try solve | cases h
  rename_i ps u hi
  split at h <;> try solve | cases h
  rename_i d0 d1 d2 d3 ha
  obtain ⟨hx,rfl,rfl⟩ := SubRun.done.inj h
  rw [List.drop_drop, ← List.length_append] at ha
  rw [← List.append_assoc]
  exact ⟨(pre ++ ps).length,ck,by simp [freshFour, Nat.add_assoc],r9_passed ha hx,hc,Decidable.byContradiction hh⟩

private theorem r9_verdict (k : PackageKind) (loc : Option Located) (v : Verdict) (fs : Facts) :
    (verdictReport k loc v fs).status ≠ .valid := by
  unfold verdictReport
  repeat' split
  all_goals simp [withFacts]

private theorem r9_stage_valid {e : Evidence} {inc : Inclusion} {doc : Option Document}
    {st : Option (List StatedTime)} {loc : Option Located} {env : FreshEnv} {fs : Facts}
    {pre qs : List Question} {u w : Nat} {ans : List Answer} {r : Report}
    (h : freshStage e inc st loc env fs pre u ans doc = .done r qs w) (hv : r.chain.status = .valid) :
    ∃ p blk ck, qs.length = p + 4 ∧
      FreshPassed qs ans p env.txHash env.number env.blockHash env.index blk ∧
      r.chain.finality = .finalized ∧ r.chain.recordedTime = some (blk.timestamp * 1000000) ∧
      r.chain.provisionalTime = none ∧ r.chain.transactionHash = some fs.txHash ∧
      r.chain.blockNumber = some fs.number ∧ r.chain.blockHash = some fs.blockHash ∧
      r.chain.chainId = some fs.chainId ∧
      Transaction.check env.raw env.chainId env.sender (some env.expected) = .ok ck ∧ ck.hash = env.txHash := by
  unfold freshStage at h
  split at h <;> try contradiction
  · rename_i v _ _ _
    cases h
    exact (r9_verdict e.kind loc v fs hv).elim
  rename_i blk ts u' hf
  obtain ⟨p,ck,hlen,hp,hc,hh⟩ := r9_fresh_valid hf
  split at h <;> try contradiction
  rename_i c he
  cases h
  refine ⟨p,blk,ck,hlen,hp,?_⟩
  unfold validReport at he
  dsimp only at he
  repeat' split at he
  all_goals cases he
  all_goals first | contradiction | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hc,hh⟩

/-- **R8.** When the chain result is `valid`, fresh_check's four questions are the run's last
four and pass every test (`FreshPassed`): the receipt has status 1 and names the block `n`, its
hash and the index; the block the provider returned for height `n` has that hash and lists the
transaction's hash `th` at that index. The block reports `n` and the receipt reports `th`.
Both finalized heads cover `n`. A decrease is at most one and equal heights require equal hashes. The recorded date is that block's
timestamp, the result is final, has no provisional time, and states `th`, `n` and the hash. `th`
is the hash of bytes that pass the local check for the file's chain id, sender and commitment
payload. The block checked is the file's for final evidence and backups (its number, hash and
index, and the file's transaction hash: revision 1); for early evidence it is the located
one (`verify_spec`). -/
theorem R8 {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {r : Report} {qs : List Question} {w : Nat}
    (h : verifyRun e doc st back ahead now ans = .done r qs w) (hv : r.chain.status = .valid) :
    ∃ p th n bh i blk, qs.length = p + 4 ∧ FreshPassed qs ans p th n bh i blk ∧
      r.chain.finality = .finalized ∧ r.chain.recordedTime = some (blk.timestamp * 1000000) ∧
      r.chain.provisionalTime = none ∧ r.chain.transactionHash = some th ∧
      r.chain.blockNumber = some n ∧ r.chain.blockHash = some bh ∧
      ∃ t cid s20 pl raw ck, e.transaction = some t ∧ Matches e ∧ pyInt e.network.chainId = some cid ∧
        r.chain.chainId = some cid ∧ senderBytes t = some s20 ∧ payload e.commitment = .ok pl ∧
        Transaction.check raw cid s20 (some pl) = .ok ck ∧ ck.hash = th ∧
        (e.kind ≠ .evidenceBeforeFinality → ∃ inc, e.inclusion = some inc ∧ pyInt inc.blockNumber = some n ∧
          inc.blockHash = bh ∧ pyInt inc.transactionIndex = some i ∧ th = t.hash) := by
  rw [machine_verify] at h
  unfold verifyOf at h
  cases ht : e.transaction <;> rw [ht] at h
  · cases h; contradiction
  rename_i t
  cases hi : e.inclusion <;> rw [hi] at h
  · cases h; contradiction
  rename_i inc
  dsimp only at h
  split at h
  · cases h; contradiction
  rename_i hm
  have hmatch : Matches e := by
    unfold matchesB at hm
    unfold Matches
    split at hm
    · rename_i c hc
      have he : c = e.commitment := by simpa using hm
      rw [hc,he]
    · contradiction
  split at h
  · cases h; contradiction
  split at h <;> try contradiction
  rename_i cid raw n i hc _ hn hj
  split at h <;> try contradiction
  rename_i s20 pl hs hp
  split at h <;> try contradiction
  · cases h; contradiction
  · cases h; contradiction
  split at h
  · rename_i hk
    split at h
    · cases h; contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    · rename_i v _ _ _
      cases h
      exact (r9_verdict e.kind none v ⟨cid,t.hash,n,inc.blockHash,now,none⟩ hv).elim
    · rename_i l _ _ _
      obtain ⟨p,b,ck,hlen,hpass,hf,hd,hpr,hth,hnum,hbh,hid,hck,hh⟩ := r9_stage_valid h hv
      exact ⟨p,l.txHash,l.number,l.blockHash,l.index,b,hlen,hpass,hf,hd,hpr,hth,hnum,hbh,
        t,cid,s20,pl,l.raw,ck,rfl,hmatch,hc,hid,hs,hp,hck,hh,fun hne => (hne hk).elim⟩
  · obtain ⟨p,b,ck,hlen,hpass,hf,hd,hpr,hth,hnum,hbh,hid,hck,hh⟩ := r9_stage_valid h hv
    exact ⟨p,t.hash,n,inc.blockHash,i,b,hlen,hpass,hf,hd,hpr,hth,hnum,hbh,
      t,cid,s20,pl,raw,ck,rfl,hmatch,hc,hid,hs,hp,hck,hh,fun _ => ⟨inc,rfl,hn,rfl,hj,rfl⟩⟩

private theorem r9_prefix {σ α : Type} (step : σ → Answer → Move σ α) (work : σ → Nat)
    (m : Move σ α) (as : List Answer) (acc : List Question) :
    ∃ tail, (drive step work m as acc).questions = acc.reverse ++ tail := by
  induction as generalizing m acc with
  | nil => cases m <;> simp [drive, SubRun.questions]
  | cons a as ih =>
    cases m with
    | ask q s =>
      obtain ⟨tail, h⟩ := ih (step s a) (q :: acc)
      exact ⟨q :: tail, by simpa [drive] using h⟩
    | _ => simp [drive, SubRun.questions]

private theorem r9_next {σ α : Type} (step : σ → Answer → Move σ α) (work : σ → Nat)
    (s : σ) (q : Question) (as : List Answer) (pre : List Question) :
    (drive step work (.ask q s) as pre.reverse).questions[pre.length]? = some q := by
  cases as with
  | nil => simp [drive, SubRun.questions]
  | cons a as =>
    obtain ⟨tail, h⟩ := r9_prefix step work (step s a) as (q :: pre.reverse)
    rw [drive, h, List.reverse_cons, List.reverse_reverse, List.append_assoc,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl

private theorem r9_position {σ α : Type} {step : σ → Answer → Move σ α} {work : σ → Nat}
    {m : Move σ α} {ans : List Answer} {k : Nat} {q : Question} {a : Answer}
    (hq : (drive step work m ans []).questions[k]? = some q) (ha : ans[k]? = some a)
    (P : List Question → Question → σ → Prop)
    (start : ∀ q s, m = .ask q s → P [] q s)
    (keep : ∀ pre q s b q' s', P pre q s → step s b = .ask q' s' → P (pre ++ [q]) q' s') :
    ∃ (pre : List Question) (s : σ), pre.length = k ∧ P pre q s ∧
      drive step work m ans [] = drive step work (step s a) (ans.drop (k + 1)) (q :: pre.reverse) := by
  generalize hr : drive step work m ans [] = r at hq ⊢
  suffices ∀ (as : List Answer) (pre : List Question) (u : Move σ α),
      ans.drop pre.length = as → pre.length ≤ k → (∀ t s, u = .ask t s → P pre t s) →
      drive step work u as pre.reverse = r →
      ∃ (ps : List Question) (s : σ), ps.length = k ∧ P ps q s ∧
        r = drive step work (step s a) (ans.drop (k + 1)) (q :: ps.reverse) by
    exact this ans [] m rfl (Nat.zero_le _) start hr
  intro as
  induction as with
  | nil =>
    intro pre u hdrop hle _ _
    have he : (ans.drop pre.length)[k - pre.length]? = some a := by
      rw [List.getElem?_drop, Nat.add_sub_of_le hle, ha]
    simp [hdrop] at he
  | cons b bs ih =>
    intro pre u hdrop hle hp hu
    cases u with
    | ask t s =>
      have ht := hp t s rfl
      have hd : ans.drop (pre ++ [t]).length = bs := by
        simpa using congrArg (List.drop 1) hdrop
      by_cases h : pre.length = k
      · subst k
        have hb : ans[pre.length]? = some b := by
          rw [← Nat.add_zero pre.length, ← List.getElem?_drop, hdrop]; rfl
        obtain rfl := Option.some.inj (hb.symm.trans ha)
        rw [← hu, r9_next] at hq
        cases hq
        simp only [List.length_append, List.length_cons, List.length_nil] at hd
        exact ⟨pre, s, rfl, ht, by rw [← hu, drive, hd]⟩
      · apply ih (pre ++ [t]) (step s b) hd (by simp; omega) (fun _ _ => keep pre t s b _ _ ht)
        simpa [drive] using hu
    | _ =>
      rw [← hu] at hq
      simp [drive, SubRun.questions, List.getElem?_eq_none hle] at hq

private theorem r9_stop {σ α : Type} {step : σ → Answer → Move σ α} {work : σ → Nat}
    {r : SubRun α} {k : Nat} {pre : List Question} {q : Question}
    {as : List Answer} {s : σ} {x : α} (hk : pre.length = k)
    (hr : r = drive step work (.done x s) as (q :: pre.reverse)) :
    k + 1 = r.questions.length ∧ ∃ w, r = .done x r.questions w := by
  subst r
  simp [drive, SubRun.questions, hk]

private theorem r9_identity_step {s : IdentityState} {q : Question} {a : Answer} {f : ProviderFail}
    (hs : q = match s.stage with
      | .chainId => .chainId
      | .genesis => .block (.num 0) false)
    (hf : (a = .unreachable ∧ f = .unreachable) ∨ (a = .rpcError ∧ f = .rpcError) ∨
      (∃ d, a = .result d ∧ malformedFor q d = true ∧ f = .malformed)) :
    identityStep s a = .done (.failed f) s := by
  rcases hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨d,rfl,hm,rfl⟩
  · rfl
  · rfl
  subst q
  cases h : s.stage with
  | chainId =>
    simp [h, malformedFor] at hm
    simp [identityStep, h, hm]
  | genesis =>
    cases hb : readBlock d <;> simp [h, malformedFor, hb, Read.isMalformed] at hm
    simp [identityStep, h, hb]

private theorem r9_identity_fail {cid : Nat} {g : Option (List UInt8)} {ans : List Answer}
    {k : Nat} {q : Question} {a : Answer} {f : ProviderFail}
    (hq : (identityRun cid g ans).questions[k]? = some q) (ha : ans[k]? = some a)
    (hf : (a = .unreachable ∧ f = .unreachable) ∨ (a = .rpcError ∧ f = .rpcError) ∨
      (∃ d, a = .result d ∧ malformedFor q d = true ∧ f = .malformed)) :
    k + 1 = (identityRun cid g ans).questions.length ∧
      ∃ w, identityRun cid g ans = .done (.failed f) (identityRun cid g ans).questions w := by
  unfold identityRun at hq ⊢
  obtain ⟨pre,s,hk,hs,hr⟩ := r9_position hq ha (fun _ t u => t = match u.stage with
    | .chainId => .chainId
    | .genesis => .block (.num 0) false)
    (by intro t u h; cases h; rfl)
    (by
      intro _ _ u b t v _ h
      unfold identityStep at h
      repeat' split at h
      all_goals cases h
      rfl)
  rw [r9_identity_step hs hf] at hr
  exact r9_stop hk hr

private theorem r9_fresh_position {env : FreshEnv} {ans : List Answer}
    {k : Nat} {q : Question} {a : Answer}
    (hq : (freshCheckRun env ans).questions[k]? = some q) (ha : ans[k]? = some a) :
    ∃ (pre : List Question) (s : FreshState), pre.length = k ∧ (q = match s.stage with
      | .identity _ i => match i.stage with
        | .chainId => .chainId
        | .genesis => .block (.num 0) false
      | .before | .after .. => .block .finalized false
      | .receipt _ => .receipt s.env.txHash
      | .block .. => .block (.num s.env.number) false) ∧
      freshCheckRun env ans =
        drive freshStep FreshState.work (freshStep s a) (ans.drop (k+1)) (q :: pre.reverse) := by
  unfold freshCheckRun at hq ⊢
  refine r9_position hq ha (fun _ t u => t = match u.stage with
    | .identity _ i => match i.stage with
      | .chainId => .chainId
      | .genesis => .block (.num 0) false
    | .before | .after .. => .block .finalized false
    | .receipt _ => .receipt u.env.txHash
    | .block .. => .block (.num u.env.number) false) ?_ ?_
  · intro _ _ h
    unfold freshStart at h
    repeat' split at h
    all_goals cases h
    rfl
  · intro _ _ u b t v _ h
    unfold freshStep at h
    split at h
    · unfold identityStep at h
      repeat' split at h
      all_goals cases h <;> rfl
    all_goals
      repeat' split at h
      all_goals cases h <;> rfl

private theorem r9_fresh_fail {env : FreshEnv} {ans : List Answer}
    {k : Nat} {q : Question} {a : Answer} {f : ProviderFail}
    (hq : (freshCheckRun env ans).questions[k]? = some q) (ha : ans[k]? = some a)
    (hf : (a = .unreachable ∧ f = .unreachable) ∨ (a = .rpcError ∧ f = .rpcError) ∨
      (∃ d, a = .result d ∧ malformedFor q d = true ∧ f = .malformed)) :
    k + 1 = (freshCheckRun env ans).questions.length ∧
      ∃ w, freshCheckRun env ans = .done (.verdict ⟨.unavailable, .providerUnreachable⟩)
        (freshCheckRun env ans).questions w := by
  obtain ⟨pre,s,hk,hs,hr⟩ := r9_fresh_position hq ha
  have stop : ∃ t, freshStep s a = .done (.verdict ⟨.unavailable, .providerUnreachable⟩) t := by
    unfold freshStep
    cases h : s.stage <;> rw [h] at hs <;> dsimp only at hs ⊢
    · rw [r9_identity_step hs hf]
      exact ⟨_, rfl⟩
    all_goals
      rcases hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨d,rfl,hm,rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      subst q
      dsimp only
      first
      | change (readBlock d).isMalformed = true at hm
        cases hb : readBlock d <;> simp [hb, Read.isMalformed] at hm
      | change (readReceipt d).isMalformed = true at hm
        cases hb : readReceipt d <;> simp [hb, Read.isMalformed] at hm
      exact ⟨_, rfl⟩
  obtain ⟨t,ht⟩ := stop
  rw [ht] at hr
  exact r9_stop hk hr

private theorem r9_locate_position {env : LocateEnv} {ans : List Answer}
    {k : Nat} {q : Question} {a : Answer}
    (hq : (locateRun env ans).questions[k]? = some q) (ha : ans[k]? = some a) :
    ∃ (pre : List Question) (s : LocateState), pre.length = k ∧
      (match s.stage with
      | .byReceipt c _ => q = .receipt c.hash ∧ ∀ n, Question.block (.num n) true ∉ pre
      | .byBlock _ _ r => q = .block (.num r.blockNumber) false ∧ ∀ n, Question.block (.num n) true ∉ pre
      | .nonce => q = .nonce s.env.sender
      | .head => q = .block .finalized false ∧ ∃ u, Question.nonce u ∈ pre
      | .search n _ => q = .block (.num n) true ∧ ∃ u, Question.nonce u ∈ pre
      | .found c .. => q = .receipt c.hash ∧ ∃ u, Question.nonce u ∈ pre) ∧
      locateRun env ans =
        drive locateStep LocateState.work (locateStep s a) (ans.drop (k+1)) (q :: pre.reverse) := by
  unfold locateRun at hq ⊢
  refine r9_position hq ha (fun pre q s => match s.stage with
    | .byReceipt c _ => q = .receipt c.hash ∧ ∀ n, Question.block (.num n) true ∉ pre
    | .byBlock _ _ r => q = .block (.num r.blockNumber) false ∧ ∀ n, Question.block (.num n) true ∉ pre
    | .nonce => q = .nonce s.env.sender
    | .head => q = .block .finalized false ∧ ∃ u, Question.nonce u ∈ pre
    | .search n _ => q = .block (.num n) true ∧ ∃ u, Question.nonce u ∈ pre
    | .found c .. => q = .receipt c.hash ∧ ∃ u, Question.nonce u ∈ pre) ?_ ?_
  · intro t s h
    unfold locateStart at h
    dsimp only at h
    repeat' split at h
    all_goals try contradiction
    unfold nextCandidate at h
    split at h <;> cases h <;> simp
  · intro pre t s b t' s' hp h
    cases b with
    | result d =>
      simp only [locateStep] at h
      cases hs : s.stage <;> rw [hs] at hp h <;> dsimp only at hp h
      all_goals
        repeat' first | split at h | dsimp only at h
        all_goals try contradiction
        all_goals try (unfold nextCandidate at h; split at h)
        all_goals cases h
        all_goals first | rfl | skip
      all_goals
        first
        | subst t; exact ⟨rfl, s.env.sender, by simp⟩
        | obtain ⟨rfl,hp⟩ := hp
          refine ⟨rfl, ?_⟩
          first
          | intro n; simp [hp n]
          | obtain ⟨u,hu⟩ := hp; exact ⟨u, by simp [hu]⟩
    | _ => contradiction

private theorem r9_malformed {α : Type} {r : Read α} (h : r.isMalformed = true) : r = .malformed := by
  cases r <;> first | rfl | contradiction

private theorem r9_locate_fail {env : LocateEnv} {ans : List Answer}
    {k : Nat} {q : Question} {a : Answer} {f : ProviderFail}
    (hq : (locateRun env ans).questions[k]? = some q) (ha : ans[k]? = some a)
    (hf : (a = .unreachable ∧ f = .unreachable) ∨ (a = .rpcError ∧ f = .rpcError) ∨
      (∃ d, a = .result d ∧ malformedFor q d = true ∧ f = .malformed)) :
    k + 1 = (locateRun env ans).questions.length ∧
      ∃ w, locateRun env ans = .done (.verdict ⟨.unavailable, match f with
        | .malformed => .malformedAnswer
        | _ => .providerUnreachable⟩) (locateRun env ans).questions w := by
  obtain ⟨pre,s,hk,hs,hr⟩ := r9_locate_position hq ha
  have stop : locateStep s a = unavailableBy s (match (generalizing := false) f with
      | .malformed => .malformedAnswer
      | _ => .providerUnreachable) := by
    rcases hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨d,rfl,hm,rfl⟩
    · rfl
    · rfl
    cases h : s.stage <;> rw [h] at hs <;> dsimp only at hs
    all_goals
      first | subst q | obtain ⟨rfl,_⟩ := hs
      simp [malformedFor] at hm
      first
      | simp only [locateStep, h, r9_malformed hm]
      | simp only [locateStep, h, hm]
  rw [stop] at hr
  unfold unavailableBy at hr
  exact r9_stop hk hr

private theorem r9_verify_fail {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {k : Nat}
    {q : Question} {a : Answer} {f : ProviderFail}
    (hq : (verifyRun e doc st back ahead now ans).questions[k]? = some q) (ha : ans[k]? = some a)
    (hf : (a = .unreachable ∧ f = .unreachable) ∨ (a = .rpcError ∧ f = .rpcError) ∨
      (∃ d, a = .result d ∧ malformedFor q d = true ∧ f = .malformed)) :
    k + 1 = (verifyRun e doc st back ahead now ans).questions.length ∧
    ∃ r w, verifyRun e doc st back ahead now ans = .done r (verifyRun e doc st back ahead now ans).questions w ∧
      r.chain.status = .unavailable ∧ (r.chain.reason = some .providerUnreachable ∨
        (f = .malformed ∧ e.kind = .evidenceBeforeFinality ∧ r.chain.reason = some .malformedAnswer)) := by
  let P := fun (z : VRun) => z.questions[k]? = some q →
    k + 1 = z.questions.length ∧ ∃ r w, z = .done r z.questions w ∧ r.chain.status = .unavailable ∧
      (r.chain.reason = some .providerUnreachable ∨
        (f = .malformed ∧ e.kind = .evidenceBeforeFinality ∧ r.chain.reason = some .malformedAnswer))
  suffices P (verifyRun e doc st back ahead now ans) from this hq
  have drop (ps : List Question) (hle : ps.length ≤ k) :
      (ans.drop ps.length)[k - ps.length]? = some a := by
    rw [List.getElem?_drop, Nat.add_sub_of_le hle, ha]
  have fresh (inc loc env fs) (ps : List Question) (w : Nat) (hn : ps[k]? ≠ some q) :
      P (freshStage e inc st loc env fs ps w ans doc) := by
    intro ht
    have hqs : (ps ++ (freshCheckRun env (ans.drop ps.length)).questions)[k]? = some q := by
      unfold freshStage at ht
      generalize freshCheckRun env (ans.drop ps.length) = z at ht ⊢
      cases z with
      | done x qs' w' =>
        cases x with
        | valid b => dsimp only at ht; split at ht <;> exact ht
        | verdict => exact ht
      | _ => exact ht
    have hle : ps.length ≤ k := Nat.le_of_not_gt fun h => hn (by rwa [List.getElem?_append_left h] at hqs)
    rw [List.getElem?_append_right hle] at hqs
    obtain ⟨hlen,w',he⟩ := r9_fresh_fail hqs (drop ps hle) hf
    unfold freshStage
    rw [he]
    refine ⟨?_, _, _, rfl, ?_⟩
    · simp only [SubRun.questions, List.length_append] at hlen ⊢; omega
    · cases loc <;> exact ⟨rfl,.inl rfl⟩
  have locate (inc : Inclusion) (cid : Nat) (s20 pl : List UInt8) (fs : Facts)
      (ps : List Question) (w : Nat) (env : LocateEnv) (hn : ps[k]? ≠ some q)
      (hk : e.kind = .evidenceBeforeFinality) :
      P (match locateRun env (ans.drop ps.length) with
        | .starved ts u => .starved (ps ++ ts) (w + u)
        | .refused why ts u => .refused why (ps ++ ts) (w + u)
        | .done (.verdict v) ts u => .done (reportOf e doc (verdictReport e.kind none v fs)) (ps ++ ts) (w + u)
        | .done (.found l) ts u =>
          freshStage e inc st (some l) (freshEnvOf e cid s20 pl l.raw l.txHash l.number l.blockHash l.index)
            ⟨cid, l.txHash, l.number, l.blockHash, now, some (l.time * 1000000)⟩ (ps ++ ts) (w + u) ans doc) := by
    by_cases hj : (ps ++ (locateRun env (ans.drop ps.length)).questions)[k]? = some q
    · have hle : ps.length ≤ k := Nat.le_of_not_gt fun h => hn (by rwa [List.getElem?_append_left h] at hj)
      rw [List.getElem?_append_right hle] at hj
      obtain ⟨hlen,u,he⟩ := r9_locate_fail hj (drop ps hle) hf
      rw [he]
      intro _
      refine ⟨?_, _, _, rfl, ?_⟩
      · simp only [SubRun.questions, List.length_append] at hlen ⊢; omega
      · cases f
        · exact ⟨rfl,.inl rfl⟩
        · exact ⟨rfl,.inl rfl⟩
        · exact ⟨rfl,.inr ⟨rfl,hk,rfl⟩⟩
    generalize locateRun env (ans.drop ps.length) = z at hj ⊢
    cases z with
    | done x ts u =>
      cases x with
      | found l => exact fresh _ _ _ _ _ _ hj
      | verdict => exact fun ht => (hj ht).elim
    | _ => exact fun ht => (hj ht).elim
  rw [machine_verify]
  unfold verifyOf
  rcases e.transaction with _ | t
  · simp [P, SubRun.questions]
  rcases e.inclusion with _ | inc
  · simp [P, SubRun.questions]
  dsimp only
  split
  · simp [P, SubRun.questions]
  split
  · simp [P, SubRun.questions]
  split <;> try solve | simp [P, SubRun.questions]
  rename_i cid raw n i _ _ _ _
  rcases senderBytes t with _ | s20
  · simp [P, SubRun.questions]
  rcases payload e.commitment with _ | pl
  · simp [P, SubRun.questions]
  dsimp only
  by_cases hi : (identityRun cid e.network.genesisHash ans).questions[k]? = some q
  · obtain ⟨hlen,w,he⟩ := r9_identity_fail hi ha hf
    rw [he]
    exact fun _ => ⟨hlen, _, _, rfl, rfl, .inl rfl⟩
  generalize identityRun cid e.network.genesisHash ans = z at hi ⊢
  cases z with
  | done x ps w =>
    cases x with
    | pass =>
      change ps[k]? ≠ some q at hi
      dsimp only
      split
      · rename_i hk
        split
        · exact fun ht => (hi ht).elim
        rcases optAll (e.otherAttempts.map hexBytes) with _ | others
        · exact fun ht => (hi ht).elim
        exact locate inc cid s20 pl _ ps w _ hi hk
      · exact fresh _ _ _ _ _ _ hi
    | _ => exact fun ht => (hi ht).elim
  | _ => exact fun ht => (hi ht).elim

/-- **R9.a** (verify). If an answer that the run consumed is `unreachable` or an RPC error, it
answers the last question asked, and the chain result is `unavailable` with reason
`provider_unreachable`. -/
theorem R9a {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {k : Nat}
    (hk : k < (verifyRun e doc st back ahead now ans).questions.length)
    (ha : ans[k]? = some .unreachable ∨ ans[k]? = some .rpcError) :
    k + 1 = (verifyRun e doc st back ahead now ans).questions.length ∧
    ∃ r w, verifyRun e doc st back ahead now ans = .done r (verifyRun e doc st back ahead now ans).questions w ∧
      r.chain.status = .unavailable ∧ r.chain.reason = some .providerUnreachable := by
  obtain ⟨q,hq⟩ : ∃ q, (verifyRun e doc st back ahead now ans).questions[k]? = some q :=
    ⟨_, List.getElem?_eq_getElem hk⟩
  rcases ha with ha | ha
  · obtain ⟨hlen,r,w,he,hs,hr⟩ := r9_verify_fail (f := .unreachable) hq ha (.inl ⟨rfl,rfl⟩)
    exact ⟨hlen,r,w,he,hs,hr.resolve_right (by rintro ⟨h,_⟩; contradiction)⟩
  · obtain ⟨hlen,r,w,he,hs,hr⟩ := r9_verify_fail (f := .rpcError) hq ha (.inr (.inl ⟨rfl,rfl⟩))
    exact ⟨hlen,r,w,he,hs,hr.resolve_right (by rintro ⟨h,_⟩; contradiction)⟩

/-- **R9.a** (identity). A consumed `unreachable` or RPC error ends `check_identity` there. -/
theorem R9a_identity {cid : Nat} {g : Option (List UInt8)} {ans : List Answer} {k : Nat}
    (hk : k < (identityRun cid g ans).questions.length)
    (ha : ans[k]? = some .unreachable ∨ ans[k]? = some .rpcError) :
    k + 1 = (identityRun cid g ans).questions.length ∧
    ((ans[k]? = some .unreachable ∧ ∃ w, identityRun cid g ans = .done (.failed .unreachable) (identityRun cid g ans).questions w) ∨
     (ans[k]? = some .rpcError ∧ ∃ w, identityRun cid g ans = .done (.failed .rpcError) (identityRun cid g ans).questions w)) := by
  obtain ⟨q,hq⟩ : ∃ q, (identityRun cid g ans).questions[k]? = some q :=
    ⟨_, List.getElem?_eq_getElem hk⟩
  rcases ha with ha | ha
  · obtain ⟨hlen,he⟩ := r9_identity_fail (f := .unreachable) hq ha (.inl ⟨rfl,rfl⟩)
    exact ⟨hlen,.inl ⟨ha,he⟩⟩
  · obtain ⟨hlen,he⟩ := r9_identity_fail (f := .rpcError) hq ha (.inr (.inl ⟨rfl,rfl⟩))
    exact ⟨hlen,.inr ⟨ha,he⟩⟩

/-- **R9.a** (locate). A consumed `unreachable` or RPC error ends locate there with
`unavailable`, `provider_unreachable` (`str(RpcError)` is `rpc_error`, not `malformed_answer`). -/
theorem R9a_locate {env : LocateEnv} {ans : List Answer} {k : Nat}
    (hk : k < (locateRun env ans).questions.length)
    (ha : ans[k]? = some .unreachable ∨ ans[k]? = some .rpcError) :
    k + 1 = (locateRun env ans).questions.length ∧
    ∃ w, locateRun env ans = .done (.verdict ⟨.unavailable, .providerUnreachable⟩) (locateRun env ans).questions w := by
  obtain ⟨q,hq⟩ : ∃ q, (locateRun env ans).questions[k]? = some q :=
    ⟨_, List.getElem?_eq_getElem hk⟩
  rcases ha with ha | ha
  · exact r9_locate_fail (f := .unreachable) hq ha (.inl ⟨rfl,rfl⟩)
  · exact r9_locate_fail (f := .rpcError) hq ha (.inr (.inl ⟨rfl,rfl⟩))

/-- **R9.a** (fresh_check). A consumed `unreachable` or RPC error ends fresh_check there with
`unavailable`, `provider_unreachable`. -/
theorem R9a_fresh {env : FreshEnv} {ans : List Answer} {k : Nat}
    (hk : k < (freshCheckRun env ans).questions.length)
    (ha : ans[k]? = some .unreachable ∨ ans[k]? = some .rpcError) :
    k + 1 = (freshCheckRun env ans).questions.length ∧
    ∃ w, freshCheckRun env ans = .done (.verdict ⟨.unavailable, .providerUnreachable⟩) (freshCheckRun env ans).questions w := by
  obtain ⟨q,hq⟩ : ∃ q, (freshCheckRun env ans).questions[k]? = some q :=
    ⟨_, List.getElem?_eq_getElem hk⟩
  rcases ha with ha | ha
  · exact r9_fresh_fail (f := .unreachable) hq ha (.inl ⟨rfl,rfl⟩)
  · exact r9_fresh_fail (f := .rpcError) hq ha (.inr (.inl ⟨rfl,rfl⟩))

/-- **R9.b** (verify). If a consumed answer is a result that fails the shape check of its
question, it answers the last question asked, and the chain result is `unavailable`: reason
`malformed_answer` when locate asked it (early evidence only), `provider_unreachable` otherwise.
Under the strict subset a block timestamp beyond the year 9999 is such a failure (the Python
raises: DIS-2). -/
theorem R9b {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {k : Nat} {q : Question} {d : JsonDoc}
    (hq : (verifyRun e doc st back ahead now ans).questions[k]? = some q)
    (ha : ans[k]? = some (.result d)) (hm : malformedFor q d = true) :
    k + 1 = (verifyRun e doc st back ahead now ans).questions.length ∧
    ∃ r w, verifyRun e doc st back ahead now ans = .done r (verifyRun e doc st back ahead now ans).questions w ∧
      r.chain.status = .unavailable ∧
      (r.chain.reason = some .providerUnreachable ∨
        (e.kind = .evidenceBeforeFinality ∧ r.chain.reason = some .malformedAnswer)) ∧
      (e.kind ≠ .evidenceBeforeFinality → r.chain.reason = some .providerUnreachable) := by
  obtain ⟨hlen,r,w,he,hs,hr⟩ := r9_verify_fail (f := .malformed) hq ha (.inr (.inr ⟨d,rfl,hm,rfl⟩))
  refine ⟨hlen,r,w,he,hs,?_,?_⟩
  · exact hr.imp_right fun h => h.2
  · intro hn
    exact hr.resolve_right fun h => hn h.2.1

/-- **R9.b** (identity). A consumed result that fails its shape check ends `check_identity`
there as malformed (reported as `provider_unreachable` by verify and fresh_check: spec section
4b, "Not crashes"). -/
theorem R9b_identity {cid : Nat} {g : Option (List UInt8)} {ans : List Answer} {k : Nat}
    {q : Question} {d : JsonDoc}
    (hq : (identityRun cid g ans).questions[k]? = some q) (ha : ans[k]? = some (.result d))
    (hm : malformedFor q d = true) :
    k + 1 = (identityRun cid g ans).questions.length ∧
    ∃ w, identityRun cid g ans = .done (.failed .malformed) (identityRun cid g ans).questions w := by
  exact r9_identity_fail (f := .malformed) hq ha (.inr (.inr ⟨d,rfl,hm,rfl⟩))

/-- **R9.b** (locate). A consumed result that fails its shape check ends locate there with
`unavailable`, `malformed_answer`. -/
theorem R9b_locate {env : LocateEnv} {ans : List Answer} {k : Nat} {q : Question} {d : JsonDoc}
    (hq : (locateRun env ans).questions[k]? = some q) (ha : ans[k]? = some (.result d))
    (hm : malformedFor q d = true) :
    k + 1 = (locateRun env ans).questions.length ∧
    ∃ w, locateRun env ans = .done (.verdict ⟨.unavailable, .malformedAnswer⟩) (locateRun env ans).questions w := by
  exact r9_locate_fail (f := .malformed) hq ha (.inr (.inr ⟨d,rfl,hm,rfl⟩))

/-- **R9.b** (fresh_check). A consumed result that fails its shape check ends fresh_check there
with `unavailable`, `provider_unreachable`. -/
theorem R9b_fresh {env : FreshEnv} {ans : List Answer} {k : Nat} {q : Question} {d : JsonDoc}
    (hq : (freshCheckRun env ans).questions[k]? = some q) (ha : ans[k]? = some (.result d))
    (hm : malformedFor q d = true) :
    k + 1 = (freshCheckRun env ans).questions.length ∧
    ∃ w, freshCheckRun env ans = .done (.verdict ⟨.unavailable, .providerUnreachable⟩) (freshCheckRun env ans).questions w := by
  exact r9_fresh_fail (f := .malformed) hq ha (.inr (.inr ⟨d,rfl,hm,rfl⟩))

private theorem rpc_joinLoop (acc : List UInt8) (vs : List (List UInt8)) :
    Rpc.joinLoop acc vs = acc.reverse ++ vs.flatMap (fun v => [0x2C, 0x20] ++ v) := by
  induction vs generalizing acc with
  | nil => simp [Rpc.joinLoop]
  | cons v vs ih => simp [Rpc.joinLoop, ih, List.reverseAux_eq]

private theorem spec_joinValues_cons (v : List UInt8) (vs : List (List UInt8)) :
    Spec.joinValues (v :: vs) = v ++ vs.flatMap (fun v => [0x2C, 0x20] ++ v) := by
  induction vs generalizing v with
  | nil => simp [Spec.joinValues]
  | cons w ws ih => simp [Spec.joinValues, ih]

private theorem rpc_joinValues (vs : List (List UInt8)) : Rpc.joinValues vs = Spec.joinValues vs := by
  cases vs with
  | nil => rfl
  | cons v vs => simp [Rpc.joinValues, rpc_joinLoop, spec_joinValues_cons]

private theorem rpc_encodingOk (hs : List (List UInt8 × List UInt8)) : Rpc.encodingOk hs = true ↔ Spec.EncodingOk hs := by
  have hc : Rpc.contentEncoding = Spec.bytesOf "content-encoding" := by decide +kernel
  have hi : Rpc.identity = Spec.bytesOf "identity" := by decide +kernel
  have hl : Rpc.lowerB = Spec.lowerB := rfl
  have hb : Rpc.isPyBlank = Spec.isPyBlank := rfl
  have hs' : Rpc.stripB = Spec.stripB := by funext v; simp [Rpc.stripB, Spec.stripB, hb]
  simp only [Rpc.encodingOk, Spec.EncodingOk, hc, hi, hl, hs', rpc_joinValues, Bool.or_eq_true,
    List.isEmpty_iff, beq_iff_eq, or_assoc]

-- Two derivations may consume different lengths. Compare them on a common
-- input, keeping track of the unconsumed suffix at each step.
private theorem utf8_prefix {c c' : Nat} {r r' : List UInt8}
    (hc : CodePoint c) (hc' : CodePoint c') (e : utf8 c ++ r = utf8 c' ++ r') : c = c' := by
  unfold CodePoint at hc hc'
  unfold utf8 at e
  -- Compare the leading bytes and recover the six-bit groups in the equal-length cases.
  (repeat' split at e) <;>
    simp only [List.cons_append, List.nil_append, List.cons.injEq, ← UInt8.toNat_inj,
      Nat.toUInt8_eq, UInt8.toNat_ofNat'] at e <;> omega

private theorem hex4_prefix {h h' r r' : List UInt8} {c c' : Nat}
    (hc : Hex4 h c) (hc' : Hex4 h' c') (e : h ++ r = h' ++ r') :
    c = c' ∧ r = r' := by
  obtain ⟨a, b, d, f, x, y, z, w, rfl, ha, hb, hd, hf, rfl⟩ := hc
  obtain ⟨a', b', d', f', x', y', z', w', rfl, ha', hb', hd', hf', rfl⟩ := hc'
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
  simp_all

-- A closing quote cannot supply any of the bytes of a second escape.
private theorem pairSplit_before_quote {p r s : List UInt8}
    (h : PairSplit p (r ++ 0x22 :: s)) : PairSplit p r := by
  obtain ⟨u, v, hi, lo, t, hp, hu, h₁, h₂, e, hv, h₃, h₄⟩ := h
  have noQuote : (0x22 : UInt8) ∉ 0x5C :: 0x75 :: v := by
    have hn : ∀ {b : UInt8} {n}, hexVal b = some n → (0x22 : UInt8) ≠ b := by
      rintro b n hb rfl
      have : hexVal 0x22 = none := by decide
      simp [this] at hb
    obtain ⟨a, b, c, d, _, _, _, _, rfl, ha, hb, hc, hd, _⟩ := hv
    simp [hn ha, hn hb, hn hc, hn hd]
  rcases List.append_eq_append_iff.mp e with ⟨xs, hx, hr⟩ | ⟨xs, hx, _⟩
  · cases xs with
    | nil => exact ⟨u, v, hi, lo, [], hp, hu, h₁, h₂, by simpa using hx.symm, hv, h₃, h₄⟩
    | cons x xs =>
      have hhead := (List.cons.inj hr).1
      exact (noQuote (by rw [hx, hhead]; simp)).elim
  · exact ⟨u, v, hi, lo, xs, hp, hu, h₁, h₂, hx, hv, h₃, h₄⟩

private theorem piece_ne_quote {p r s : List UInt8} {c : Nat}
    (h : Piece p c) : p ++ r ≠ 0x22 :: s := by
  intro e
  cases h with
  | raw c hc _ hq _ => exact hq (utf8_prefix hc (c' := 0x22) (r' := s) (by unfold CodePoint; decide) e)
  | _ => exact (by decide : (0x5C : UInt8) ≠ 0x22) (List.cons.inj e).1

private theorem piece_prefix {p p' r r' : List UInt8} {c c' : Nat}
    (h : Piece p c) (h' : Piece p' c') (hn : ¬ PairSplit p r) (hn' : ¬ PairSplit p' r')
    (e : p ++ r = p' ++ r') : c = c' ∧ r = r' := by
  cases h
  case raw hc _ _ hb =>
    cases h'
    case raw hc' _ _ _ =>
      obtain rfl := utf8_prefix hc hc' e
      exact ⟨rfl, List.append_cancel_left e⟩
    all_goals exact (hb (utf8_prefix hc (c' := 0x5C) (by unfold CodePoint; decide) e)).elim
  all_goals
    cases h'
    case raw hc _ _ hb =>
      exact (hb (utf8_prefix hc (c' := 0x5C) (by unfold CodePoint; decide) e.symm)).elim
  all_goals simp +decide [List.append_assoc] at e
  case unit.unit _ hu _ hu' => exact hex4_prefix hu hu' e
  case unit.pair _ hu _ _ _ _ hhi hlo hi₁ hi₂ lo₁ lo₂ =>
    obtain ⟨rfl, hr⟩ := hex4_prefix hu hhi e
    exact (hn ⟨_, _, _, _, r', rfl, hu, hi₁, hi₂, hr, hlo, lo₁, lo₂⟩).elim
  case pair.unit _ _ _ _ hhi hlo hi₁ hi₂ lo₁ lo₂ _ hu =>
    obtain ⟨rfl, hr⟩ := hex4_prefix hu hhi e.symm
    exact (hn' ⟨_, _, _, _, r, rfl, hu, hi₁, hi₂, hr, hlo, lo₁, lo₂⟩).elim
  case pair.pair _ _ _ _ hh hl _ _ _ _ _ _ _ _ hh' hl' _ _ _ _ =>
    obtain ⟨rfl, er⟩ := hex4_prefix hh hh' e
    obtain ⟨rfl, hr⟩ := hex4_prefix hl hl' (List.cons.inj (List.cons.inj er).2).2
    exact ⟨rfl, hr⟩
  all_goals exact ⟨rfl, e⟩

private theorem chars_prefix {b b' r r' : List UInt8} {cs cs' : List Nat}
    (h : Chars b cs) (h' : Chars b' cs') (e : b ++ 0x22 :: r = b' ++ 0x22 :: r') :
    cs = cs' ∧ r = r' := by
  induction h generalizing b' cs' with
  | nil =>
    cases h' with
    | nil => exact ⟨rfl, (List.cons.inj e).2⟩
    | cons _ _ _ _ hp _ _ =>
      rw [List.append_assoc] at e
      exact (piece_ne_quote hp e.symm).elim
  | cons _ _ _ _ hp _ hn ih =>
    rw [List.append_assoc] at e
    cases h' with
    | nil => exact (piece_ne_quote hp e).elim
    | cons _ _ _ _ hp' ht' hn' =>
      rw [List.append_assoc] at e
      obtain ⟨rfl, et⟩ := piece_prefix hp hp' (fun a => hn (pairSplit_before_quote a))
        (fun a => hn' (pairSplit_before_quote a)) e
      obtain ⟨rfl, hr⟩ := ih ht' et
      exact ⟨rfl, hr⟩

private theorem strLit_prefix {b b' r r' : List UInt8} {cs cs' : List Nat}
    (h : StrLit b cs) (h' : StrLit b' cs') (e : b ++ r = b' ++ r') :
    cs = cs' ∧ r = r' := by
  obtain ⟨u, rfl, hu⟩ := h
  obtain ⟨v, rfl, hv⟩ := h'
  rw [List.append_assoc, List.append_assoc] at e
  exact chars_prefix hu hv (List.cons.inj e).2

-- Numbers retain their spelling. It suffices to recover the maximal run
-- of digits, signs, decimal points and exponent markers.
private theorem num_bytes {t : List UInt8} (h : NumOk t) :
    t ≠ [] ∧ ∀ a ∈ t, (isDigit a || [0x2B, 0x2D, 0x2E, 0x45, 0x65].contains a) = true := by
  obtain ⟨i, f, x, ⟨s, fp, ep, rfl, hs, hi, hf, he⟩, _⟩ := h
  have digits : i ≠ [] ∧ ∀ a ∈ i, isDigit a = true := by
    rcases hi with rfl | ⟨d, ds, rfl, hd, hd', hds⟩
    · simp [isDigit]
    · refine ⟨List.cons_ne_nil _ _, List.forall_mem_cons.mpr ⟨?_, hds⟩⟩
      simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨UInt8.le_trans (by decide : (0x30 : UInt8) ≤ 0x31) hd, hd'⟩
  refine ⟨by simp [digits.1], ?_⟩
  simp only [List.forall_mem_append]
  refine ⟨⟨⟨?_, fun a ha => by simp [digits.2 a ha]⟩, ?_⟩, ?_⟩
  · rcases hs with rfl | rfl <;> simp
  · rcases hf with ⟨rfl, _⟩ | ⟨rfl, _, hds⟩
    · simp
    · exact List.forall_mem_cons.mpr ⟨by decide, fun a ha => by simp [hds a ha]⟩
  · rcases he with ⟨rfl, _⟩ | ⟨e, sg, ds, rfl, he, ⟨_, hds⟩, hsg⟩
    · simp
    · refine List.forall_mem_append.mpr ⟨List.forall_mem_cons.mpr ⟨?_, ?_⟩,
        fun a ha => by simp [hds a ha]⟩
      · rcases he with rfl | rfl <;> decide
      · rcases hsg with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp

private theorem num_start {t : List UInt8} (h : NumOk t) (r : List UInt8) :
    ∃ a s, t ++ r = a :: s ∧ (isDigit a || [0x2B, 0x2D, 0x2E, 0x45, 0x65].contains a) = true := by
  obtain ⟨hne, ha⟩ := num_bytes h
  cases t with
  | nil => exact (hne rfl).elim
  | cons a t => exact ⟨a, t ++ r, rfl, ha a (by simp)⟩

private theorem value_start {d : Nat} {t : List UInt8} {v : Json} (h : Value d t v) (r : List UInt8) :
    ∃ a s, t ++ r = a :: s ∧ isWs a = false ∧ a ≠ 0xEF ∧ a ≠ 0x5D := by
  cases h
  case num hn =>
    obtain ⟨a, s, e, ha⟩ := num_start hn r
    refine ⟨a, s, e, ?_⟩
    simp [isWs, isDigit, UInt8.le_iff_toNat_le, ← UInt8.toNat_inj, UInt8.toNat_ofNat] at ha ⊢
    omega
  case str hs =>
    obtain ⟨_, rfl, _⟩ := hs
    exact ⟨0x22, _, rfl, by decide⟩
  all_goals exact ⟨_, _, rfl, by decide⟩

private theorem num_take {t w r : List UInt8} (hn : NumOk t) (hw : Ws w)
    (hr : ∀ a ∈ r.head?, a ∈ [0x2C, 0x5D, 0x7D]) :
    (t ++ (w ++ r)).takeWhile (fun a => isDigit a || [0x2B, 0x2D, 0x2E, 0x45, 0x65].contains a) = t := by
  rw [List.takeWhile_append_of_pos (num_bytes hn).2]
  suffices (w ++ r).takeWhile (fun a => isDigit a || [0x2B, 0x2D, 0x2E, 0x45, 0x65].contains a) = []
    by rw [this, List.append_nil]
  cases w with
  | nil =>
    cases r with
    | nil => rfl
    | cons a r =>
      have ha := hr a rfl
      simp at ha
      rcases ha with rfl | rfl | rfl <;> rfl
  | cons a w =>
    have ha := hw a (by simp)
    simp [isWs, or_assoc] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> rfl

private theorem num_prefix {d : Nat} {t t' w w' r r' : List UInt8} {v' : Json}
    (hn : NumOk t) (h' : Value d t' v') (hw : Ws w) (hw' : Ws w')
    (hr : ∀ a ∈ r.head?, a ∈ [0x2C, 0x5D, 0x7D]) (hr' : ∀ a ∈ r'.head?, a ∈ [0x2C, 0x5D, 0x7D])
    (e : t ++ (w ++ r) = t' ++ (w' ++ r')) : Json.num t = v' ∧ w ++ r = w' ++ r' := by
  cases h'
  case num hn' =>
    have he := num_take hn hw hr
    rw [e, num_take hn' hw' hr'] at he
    subst t'
    exact ⟨rfl, List.append_cancel_left e⟩
  case' str hs => obtain ⟨_, rfl, _⟩ := hs
  all_goals
    obtain ⟨a, s, he, ha⟩ := num_start hn (w ++ r)
    rw [e] at he
    rw [← (List.cons.inj he).1] at ha
    contradiction

private theorem drop_value_ws {d : Nat} {w t : List UInt8} {v : Json}
    (hw : Ws w) (hv : Value d t v) (r : List UInt8) :
    (w ++ (t ++ r)).dropWhile isWs = t ++ r := by
  obtain ⟨a, s, e, ha, _⟩ := value_start hv r
  rw [List.dropWhile_append_of_pos hw, e, List.dropWhile_cons_of_neg (by simp [ha])]

private theorem drop_sep_ws {w r : List UInt8} (hw : Ws w)
    (hr : ∀ a ∈ r.head?, a ∈ [0x2C, 0x5D, 0x7D]) :
    (w ++ r).dropWhile isWs = r := by
  rw [List.dropWhile_append_of_pos hw]
  cases r with
  | nil => rfl
  | cons a r =>
    have ha := hr a rfl
    simp at ha
    rcases ha with rfl | rfl | rfl <;> rfl

private theorem key_prefix {w k u r w' k' u' r' : List UInt8} {cs cs' : List Nat}
    (hw : Ws w) (hk : StrLit k cs) (hu : Ws u)
    (hw' : Ws w') (hk' : StrLit k' cs') (hu' : Ws u')
    (e : w ++ (k ++ (u ++ 0x3A :: r)) = w' ++ (k' ++ (u' ++ 0x3A :: r'))) :
    cs = cs' ∧ r = r' := by
  have he := congrArg (List.dropWhile isWs) e
  rw [drop_value_ws hw (.str 0 _ _ hk), drop_value_ws hw' (.str 0 _ _ hk')] at he
  obtain ⟨hc, et⟩ := strLit_prefix hk hk' he
  have ht := congrArg (List.dropWhile isWs) et
  rw [List.dropWhile_append_of_pos hu, List.dropWhile_append_of_pos hu'] at ht
  exact ⟨hc, (List.cons.inj ht).2⟩

private theorem items_ne_empty {d : Nat} {b w r r' : List UInt8} {xs : List Json}
    (hi : Items d b xs) (hw : Ws w) : b ++ r ≠ w ++ 0x5D :: r' := by
  intro e
  have he := congrArg (List.dropWhile isWs) e
  rw [List.dropWhile_append_of_pos hw] at he
  cases hi with
  | one _ _ _ _ _ hl hv _ | cons _ _ _ _ _ _ _ hl hv _ _ =>
    simp only [List.append_assoc, drop_value_ws hl hv] at he
    obtain ⟨a, s, ha, _, _, hn⟩ := value_start hv _
    exact hn (List.cons.inj (ha.symm.trans he)).1

private theorem members_ne_empty {d : Nat} {b w r r' : List UInt8} {xs : List (List Nat × Json)}
    (hm : Members d b xs) (hw : Ws w) : b ++ r ≠ w ++ 0x7D :: r' := by
  intro e
  have he := congrArg (List.dropWhile isWs) e
  rw [List.dropWhile_append_of_pos hw] at he
  cases hm with
  | one _ _ _ _ _ _ _ _ _ hl hk _ _ _ _ | cons _ _ _ _ _ _ _ _ _ _ _ hl hk _ _ _ _ _ =>
    obtain ⟨_, rfl, _⟩ := hk
    simp only [List.append_assoc, List.dropWhile_append_of_pos hl] at he
    exact (by decide : (0x22 : UInt8) ≠ 0x7D) (List.cons.inj he).1

-- Compare values together with their surrounding whitespace. Only the next
-- separator (or end of input) constrains the suffix, which is returned intact.
private theorem value_prefix {d : Nat} {t t' : List UInt8} {v v' : Json}
    (h : Value d t v) (h' : Value d t' v') {l l' w w' r r' : List UInt8}
    (hl : Ws l) (hl' : Ws l') (hw : Ws w) (hw' : Ws w')
    (hr : ∀ a ∈ r.head?, a ∈ [0x2C, 0x5D, 0x7D]) (hr' : ∀ a ∈ r'.head?, a ∈ [0x2C, 0x5D, 0x7D])
    (e : l ++ (t ++ (w ++ r)) = l' ++ (t' ++ (w' ++ r'))) : v = v' ∧ r = r' := by
  have hv := h
  induction h using Value.rec
    (motive_2 := fun d b xs _ => ∀ {b' xs' r r'}, Items d b' xs' →
      b ++ 0x5D :: r = b' ++ 0x5D :: r' → xs = xs' ∧ r = r')
    (motive_3 := fun d b xs _ => ∀ {b' xs' r r'}, Members d b' xs' →
      b ++ 0x7D :: r = b' ++ 0x7D :: r' → xs = xs' ∧ r = r')
    generalizing t' v' l l' w w' r r'
  -- A comma distinguishes the recursive case from the last element.
  case one hl hv hw ih _ _ _ _ hi e | cons hl hv hw _ ih tail _ _ _ _ hi e =>
    cases hi with
    | one _ _ _ _ _ hl' hv' hw' | cons _ _ _ _ _ _ _ hl' hv' hw' ht' =>
      simp only [List.append_assoc, List.cons_append] at e
      obtain ⟨rfl, er⟩ := ih hv' hl hl' hw hw' (by simp) (by simp) e hv
      simp at er <;> first
      | exact ⟨rfl, er⟩
      | obtain ⟨rfl, hr⟩ := tail ht' er
        exact ⟨rfl, hr⟩
  -- For members, first compare the keys and consume the colon.
  case' one hw hk hu hl hv hz => intro ih _ _ _ _ hm e
  case' cons hw hk hu hl hv hz _ ih => intro tail _ _ _ _ hm e
  case one | cons =>
    cases hm with
    | one _ _ _ _ _ _ _ _ _ hw' hk' hu' hl' hv' hz'
    | cons _ _ _ _ _ _ _ _ _ _ _ hw' hk' hu' hl' hv' hz' ht' =>
      simp only [List.append_assoc, List.cons_append] at e
      obtain ⟨rfl, et⟩ := key_prefix hw hk hu hw' hk' hu' e
      obtain ⟨rfl, er⟩ := ih hv' hl hl' hz hz' (by simp) (by simp) et hv
      simp at er <;> first
      | exact ⟨rfl, er⟩
      | obtain ⟨rfl, hr⟩ := tail ht' er
        exact ⟨rfl, hr⟩
  -- Strip leading whitespace. It now suffices to identify the value and
  -- everything after it, including the trailing whitespace.
  all_goals
    have et := congrArg (List.dropWhile isWs) e
    rw [drop_value_ws hl hv, drop_value_ws hl' h'] at et
    rw [← drop_sep_ws hw hr, ← drop_sep_ws hw' hr']
    apply And.imp id (congrArg (List.dropWhile isWs))
  case num hn => exact num_prefix hn h' hw hw' hr hr' et
  case' str hs => obtain ⟨_, rfl, hc⟩ := hs
  all_goals
    cases h'
    case num hn =>
      have he := num_prefix hn hv hw' hw hr' hr et.symm
      exact ⟨he.1.symm, he.2.symm⟩
    case' str hs => obtain ⟨_, rfl, hc'⟩ := hs
  all_goals simp [bytesOf] at et
  case str.str =>
    obtain ⟨rfl, er⟩ := chars_prefix hc hc' et
    exact ⟨rfl, er⟩
  case emptyArr.arr hblank _ _ hi => exact (items_ne_empty hi hblank et.symm).elim
  case arr.emptyArr hi _ _ hblank => exact (items_ne_empty hi hblank et).elim
  case emptyObj.obj hblank _ _ hm => exact (members_ne_empty hm hblank et.symm).elim
  case obj.emptyObj hm _ _ hblank => exact (members_ne_empty hm hblank et).elim
  case arr.arr ih _ _ hi' =>
    obtain ⟨rfl, er⟩ := ih hi' et
    exact ⟨rfl, er⟩
  case obj.obj ih _ _ hm' =>
    obtain ⟨rfl, er⟩ := ih hm' et
    exact ⟨rfl, er⟩
  case emptyArr.emptyArr hblank _ hblank' | emptyObj.emptyObj hblank _ hblank' =>
    have er := congrArg (List.dropWhile isWs) et
    rw [List.dropWhile_append_of_pos hblank, List.dropWhile_append_of_pos hblank'] at er
    exact ⟨rfl, (List.cons.inj er).2⟩
  all_goals exact ⟨rfl, et⟩

private theorem value_ne_bom {d : Nat} {t w r s : List UInt8} {v : Json}
    (hw : Ws w) (hv : Value d t v) : w ++ (t ++ r) ≠ bom ++ s := by
  intro e
  cases w with
  | nil =>
    obtain ⟨a, u, ha, _, hn, _⟩ := value_start hv r
    exact hn (List.cons.inj (ha.symm.trans e)).1
  | cons a w =>
    have ha := hw a (by simp)
    rw [(List.cons.inj e).1] at ha
    contradiction

/-- The grammar reads one value from a text: `Text` is a function of the bytes. -/
private theorem text_unique {src : JsonSource} {b : List UInt8} {v v' : Json} (h : Text src b v)
    (h' : Text src b v') : v = v' := by
  obtain ⟨p, l, t, w, hb, hp, hl, hw, hv, _⟩ := h
  obtain ⟨p', l', t', w', hb', hp', hl', hw', hv', _⟩ := h'
  have e := hb.symm.trans hb'
  simp only [List.append_assoc] at e
  have et : l ++ (t ++ w) = l' ++ (t' ++ w') := by
    rcases hp with rfl | ⟨_, rfl⟩ <;> rcases hp' with rfl | ⟨_, rfl⟩
    · exact e
    · exact (value_ne_bom hl hv e).elim
    · exact (value_ne_bom hl' hv' e.symm).elim
    · exact List.append_cancel_left e
  exact (value_prefix hv hv' hl hl' hw hw' (r := []) (r' := []) (by simp) (by simp)
    (by simpa using et)).1

private theorem reader_kinds {d : JsonDoc} {v : Spec.Json} (h : Holds d v) :
    (d.isObject = true ↔ ∃ kvs, v = .obj kvs) ∧ (d.isNull = true ↔ v = .null) := by
  obtain ⟨k, hv⟩ := h
  generalize he : slice d = t at hv
  have head {a : UInt8} {r : List UInt8} (e : slice d = a :: r) : d.byte0 = a :=
    (reader_cons (b := d.text) (i := d.start) (n := d.stop) e).2.2.1
  cases hv
  case num hn =>
    obtain ⟨a, r, rfl, ha⟩ := reader_num_head hn
    simp only [JsonDoc.isObject, JsonDoc.isNull, head he, beq_iff_eq]
    have hn₁ : a ≠ 123 := by rintro rfl; contradiction
    have hn₂ : a ≠ 110 := by rintro rfl; contradiction
    simp [hn₁, hn₂]
  case' str hs => obtain ⟨_, rfl, _⟩ := hs
  all_goals
    have e := head he
    simp +decide [JsonDoc.isObject, JsonDoc.isNull, e]

/-- `isObject` on a slice that holds `v`: `v` is an object. -/
private theorem doc_isObject {d : JsonDoc} {v : Json} (h : Holds d v) :
    d.isObject = true ↔ ∃ kvs, v = .obj kvs := by
  exact (reader_kinds h).1

/-- `isNull` on a slice that holds `x`: `x` is `null`. -/
private theorem doc_isNull {d : JsonDoc} {x : Json} (h : Holds d x) : d.isNull = true ↔ x = .null := by
  exact (reader_kinds h).2

private theorem reader_key_text {k : List UInt8} {cs} (hk : StrLit k cs) :
    Text .answer k (.str cs) :=
  ⟨[],[],k,[],by simp,.inl rfl,by simp [Ws],by simp [Ws],.str _ _ _ hk,by simp⟩

-- Recover the meaning of the key from the actual end returned by strEnd.
-- The comparison uses the narrower slice ending there.
private theorem reader_key_eq {b : ByteArray} {i stop n : Nat}
    (hb : Checker.Json.byteAt b stop i = 34)
    (hend : Checker.Json.strEnd b false stop (stop+1) (i+1) = some n) (key : List UInt8) :
    ∃ cs, Text .answer (slice ⟨b,i,n⟩) (.str cs) ∧
      JsonDoc.strEq ⟨b,i,n⟩ key = (cs == key.map UInt8.toNat) := by
  obtain ⟨k,cs,hk,hn,hbytes,_⟩ := reader_str_sound hb hend
  have h : slice ⟨b,i,n⟩ = k := by rw [hn,reader_slice hbytes]
  refine ⟨cs, by rw [h]; exact reader_key_text hk, ?_⟩
  let test := fun (rest : List UInt8) (c : Nat) => match rest with
    | k :: ks => if k.toNat = c then some ks else none
    | [] => none
  have aux {j f : Nat} {u : List UInt8} {xs} (hu : Chars u xs)
      (hf : u.length < f) (e : slice ⟨b,j,n⟩ = u ++ [34]) (z : List UInt8) :
      Checker.Json.strFold b n test f j z = some [] ↔ xs = z.map UInt8.toNat := by
    induction hu generalizing j f z with
    | nil =>
      obtain ⟨hi,_,ha,_⟩ := reader_cons e
      cases f with
      | zero => omega
      | succ =>
        rw [Checker.Json.strFold, Checker.Json.strStep, ite_eq_left hi, ha]
        cases z <;> simp
    | cons p t c cs hp _ hn ih =>
      rw [List.append_assoc] at e
      rw [List.length_append] at hf
      have hpos := reader_piece_pos hp
      cases f with
      | zero => omega
      | succ f =>
        rw [Checker.Json.strFold, reader_piece (s := false) hp hn e (by simp)]
        have hi := ih (f := f) (by omega) (reader_rest e)
        cases z with
        | nil => simp [test]
        | cons a z =>
          by_cases ha : a.toNat = c
          · subst c
            simpa [test] using hi z
          · simp [test, ha, Ne.symm ha]
  obtain ⟨t,rfl,ht⟩ := hk
  obtain ⟨_,_,ha,he⟩ := reader_cons h
  have hl := reader_bound he
  have haux := aux ht (f := n+1) (by omega) he key
  unfold JsonDoc.strEq JsonDoc.foldStr JsonDoc.byte0
  simp only [ha, beq_self_eq_true, ↓reduceIte]
  change (match Checker.Json.strFold b n test (n+1) (i+1) key with
    | some [] => true | _ => false) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, ← haux]
  split
  · simpa using (by assumption : Checker.Json.strFold b n test (n+1) (i+1) key = some [])
  · rename_i hne
    exact iff_of_false (by decide) hne

-- Relate the previously found slice to the fallback value x.  Looking
-- through the remaining members in reverse gives priority to later matches.
private theorem reader_members {b : ByteArray} {i n f d : Nat} {t r : List UInt8} {kvs}
    (hm : Members d t kvs) (h : slice ⟨b,i,n⟩ = t ++ 125 :: r) (hf : n-i < f)
    (key : List UInt8) {a : Option JsonDoc} {x : Option Spec.Json}
    (ha : Option.Rel (fun e v => e.text = b ∧ Holds e v) a x) :
    let j := Checker.Json.skipWs b n (n+1) i
    Checker.Json.byteAt b n j = 34 ∧
    ∃ y, Checker.Json.membersFold b n (fun found k v => some (if k.strEq key then some v else found))
      f j a = some y ∧ Option.Rel (fun e v => e.text = b ∧ Holds e v)
        y (((Spec.Json.obj kvs).field (key.map UInt8.toNat)).or x) := by
  induction f generalizing i t kvs a x with
  | zero => omega
  | succ f ih =>
    cases hm with
    | one _ w k u l t z cs v hw hk hu hl hv hz
    | cons _ w k u l t z more cs v vs hw hk hu hl hv hz hm =>
      simp only [List.append_assoc, List.cons_append] at h
      have h₁ := reader_rest h
      have h₂ := reader_rest h₁
      have h₃ := reader_rest h₂
      obtain ⟨hlc,_,hc,h₄⟩ := reader_cons h₃
      have h₅ := reader_rest h₄
      have h₆ := reader_rest h₅
      obtain ⟨hs,_,hsb,h₇⟩ := reader_cons (reader_rest h₆)
      obtain ⟨hb,he⟩ := reader_str (s := false) hk h₁ (by simp)
      have e₀ := reader_skip hw h (by obtain ⟨_,rfl,_⟩ := hk; rfl)
      have e₁ := reader_skip hu h₂ (by rfl)
      have e₂ := reader_skip hl h₄ (by obtain ⟨_,_,rfl,hv,_⟩ := reader_start hv; exact hv)
      have e₃ := reader_skip hz h₆ (by rfl)
      have ev := reader_value (s := false) (lim := n) hv h₅ (reader_separator hz (by simp))
        (by simp) (.inr (Nat.le_refl n))
      let j := i+w.length+k.length+u.length+1+l.length
      let doc : JsonDoc := ⟨b,j,j+t.length⟩
      obtain ⟨cs', hcs', eq⟩ := reader_key_eq hb he key
      rw [reader_slice h₁] at hcs'
      rw [Spec.Json.str.inj (text_unique hcs' (reader_key_text hk))] at eq
      have ha' : Option.Rel (fun e v => e.text = b ∧ Holds e v)
          (if cs == key.map UInt8.toNat then some doc else a)
          (((Spec.Json.obj [(cs,v)]).field (key.map UInt8.toNat)).or x) := by
        have hv' : Holds doc v := by
          refine ⟨d, ?_⟩
          change Value d (slice ⟨b,j,j+t.length⟩) v
          rw [reader_slice h₅]
          exact hv
        by_cases hcs : cs == key.map UInt8.toNat
        · simp [hcs, Spec.Json.field, Option.or]
          exact ⟨rfl,hv'⟩
        · simp [hcs, Spec.Json.field, Option.or]
          exact ha
      dsimp only
      rw [e₀]
      refine ⟨hb,?_⟩
      rw [Checker.Json.membersFold, ite_eq_left hb, he]
      dsimp only
      rw [e₁,hc,ite_eq_left rfl,e₂,Checker.Json.skipValue,ev]
      dsimp only
      rw [eq,e₃,hsb]
      first
      | exact ⟨_,rfl,ha'⟩
      | obtain ⟨_,y,ey,hy⟩ := ih hm h₇ (by omega) ha'
        refine ⟨y,ey,?_⟩
        simpa only [Spec.Json.field, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.find?_append, Option.map_or, Option.or_assoc] using hy

/-- `field` on an object's slice with an ASCII key: the last member of that key (`Json.field`),
as a slice of the same text that holds its value; `none` when no member has the key. -/
private theorem doc_field {d : JsonDoc} {kvs : List (List Nat × Json)} (h : Holds d (.obj kvs))
    (key : List UInt8) (hk : ∀ c ∈ key, c < 0x80) :
    (d.field key = none → (Json.obj kvs).field (key.map UInt8.toNat) = none) ∧
    (∀ e, d.field key = some e →
      e.text = d.text ∧ ∃ x, (Json.obj kvs).field (key.map UInt8.toNat) = some x ∧ Holds e x) := by
  -- strEq compares code points directly, which also works for non-ASCII query bytes.
  have _ := hk
  obtain ⟨b,i,n⟩ := d
  have rel : Option.Rel (fun e v => e.text = b ∧ Holds e v)
      (JsonDoc.field ⟨b,i,n⟩ key) ((Spec.Json.obj kvs).field (key.map UInt8.toNat)) := by
    obtain ⟨d,hv⟩ := h
    generalize he : slice ⟨b,i,n⟩ = t at hv
    unfold JsonDoc.field JsonDoc.foldMembers JsonDoc.byte0
    cases hv with
    | emptyObj _ w hw =>
      obtain ⟨_,_,ha,ht⟩ := reader_cons he
      have hb := (reader_cons (reader_rest ht)).2.2.1
      simp only [ha, beq_self_eq_true, ↓reduceIte, reader_skip hw ht (by rfl), hb]
      exact .none
    | obj _ t _ hm =>
      obtain ⟨_,_,ha,ht⟩ := reader_cons he
      obtain ⟨hb,y,hy,hr⟩ := reader_members (f := n+1) (r := []) hm ht (by omega) key .none
      simp only [ha, beq_self_eq_true, ↓reduceIte, hb, show ((34 : UInt8) == 125) = false by rfl,
        Bool.false_eq_true, hy]
      simpa using hr
  generalize (Spec.Json.obj kvs).field (key.map UInt8.toNat) = z at rel ⊢
  constructor
  · intro he
    rw [he] at rel
    cases rel
    rfl
  · intro e he
    rw [he] at rel
    cases rel with
    | some h => exact ⟨h.1,_,rfl,h.2⟩

private theorem codes_error : codesOf "error" = Rpc.errorKey.map UInt8.toNat := by decide +kernel
private theorem codes_result : codesOf "result" = Rpc.resultKey.map UInt8.toNat := by decide +kernel
private theorem ascii_error : ∀ c ∈ Rpc.errorKey, c < 0x80 := by decide +kernel
private theorem ascii_result : ∀ c ∈ Rpc.resultKey, c < 0x80 := by decide +kernel

/-- A field of a value is there only for an object. -/
private theorem field_obj {v x : Json} {k : List Nat} (h : v.field k = some x) : ∃ kvs, v = .obj kvs := by
  cases v <;> simp [Json.field] at h ⊢

namespace Spec

def queue (vs : List Json) (v : Json) : List Json :=
  match v with
  | .arr _ | .obj _ => v :: vs
  | _ => vs

/-- Process at most one container per input byte. In every object the list
of decoded names must have no duplicates, including inside ignored fields. -/
def Unique : Nat → List Json → Prop
  | _, [] => True
  | 0, _ :: _ => False
  | n + 1, v :: vs =>
    match v with
    | .obj kvs => (kvs.map Prod.fst).Nodup ∧ Unique n ((kvs.map Prod.snd).foldl queue vs)
    | .arr xs => Unique n (xs.foldl queue vs)
    | _ => Unique n vs

def Envelope (size : Nat) (v : Json) : Prop :=
  v.field (codesOf "id") = some (.num [49]) ∧
  v.field (codesOf "jsonrpc") = some (.str (codesOf "2.0")) ∧ Unique size [v]

end Spec

private def pending : List JsonDoc → List Json → Prop
  | [], [] => True
  | d :: ds, v :: vs => Holds d v ∧ pending ds vs
  | _, _ => False

private theorem queue_ok {d : JsonDoc} {v : Json} (h : Holds d v) {ds vs}
    (ht : pending ds vs) : pending (Rpc.enqueue ds d) (queue vs v) := by
  cases v <;> simp [Rpc.enqueue, queue, (slice_kinds h).2.1, (slice_kinds h).2.2.1, pending, h, ht]

private theorem str_key {d : JsonDoc} {cs} (h : Holds d (.str cs)) : d.str? = some cs := by
  rw [JsonDoc.str?, slice_foldStr h]
  suffices ∀ xs acc : List Nat, xs.foldlM (fun s c => some (c :: s)) acc = some (xs.reverse ++ acc) by
    simp [strOf, this]
  intro xs
  induction xs with
  | nil => intro; rfl
  | cons a as ih => intro; simp [ih]

private theorem keys_loop (fuel : Nat) {ds vs} (hp : pending ds vs) :
    Rpc.uniqueKeys fuel ds = true ↔ Unique fuel vs := by
  induction fuel generalizing ds vs with
  | zero => cases ds <;> cases vs <;> simp_all [pending, Rpc.uniqueKeys, Unique]
  | succ n ih =>
    cases ds with
    | nil => cases vs <;> simp_all [pending, Rpc.uniqueKeys, Unique]
    | cons d ds =>
      cases vs with
      | nil => contradiction
      | cons v vs =>
        obtain ⟨h,ht⟩ := (show Holds d v ∧ pending ds vs from hp)
        rw [Rpc.uniqueKeys, Rpc.children]
        cases v <;> simp only [Unique, (slice_kinds h).2.1, (slice_kinds h).2.2.1,
          Bool.false_eq_true, ↓reduceIte] <;> try exact ih ht
        case arr xs =>
          obtain ⟨ps,rfl,hrel,hm⟩ := slice_items h
          rw [hm]
          clear h hp hm
          induction ps generalizing ds vs with
          | nil => exact ih ht
          | cons p ps step =>
            obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp hrel
            exact step _ _ (queue_ok ha ht) hb
        case obj xs =>
          obtain ⟨ps,rfl,hrel,hm⟩ := member_slices h
          rw [hm]
          clear h hp hm
          suffices ∀ keys : List (List Nat),
              (match (ps.foldlM (fun s p => Rpc.addMember s p.1.1 p.1.2) (keys, ds)).map Prod.snd with
              | none => false
              | some more => Rpc.uniqueKeys n more) = true ↔
              (((ps.map Prod.snd).map Prod.fst).Nodup ∧
                ∀ k ∈ (ps.map Prod.snd).map Prod.fst, k ∉ keys) ∧
              Unique n (((ps.map Prod.snd).map Prod.snd).foldl queue vs) by
            simpa using! this []
          induction ps generalizing ds vs with
          | nil => intro keys; simpa using ih ht
          | cons p ps step =>
            intro keys
            obtain ⟨⟨hk,hv,_⟩,hb⟩ := List.forall_mem_cons.mp hrel
            simp only [List.map_cons, List.foldl_cons, List.foldlM_cons, Rpc.addMember.eq_def (keys, ds), str_key hk,
              List.contains_iff_mem, List.nodup_cons, List.forall_mem_cons]
            by_cases he : p.2.1 ∈ keys
            · simp [he]
            simp only [he, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, not_false_eq_true, true_and]
            rw [step _ _ (queue_ok hv ht) hb]
            simp only [List.mem_cons, not_or, forall_and]
            grind

private theorem no_field {d : JsonDoc} (ha : d.isObject = false) (k : List UInt8) :
    d.field k = none := by
  unfold JsonDoc.isObject at ha
  simp [JsonDoc.field, JsonDoc.foldMembers, ha]

private theorem labelled_ok {d : JsonDoc} {v : Json} (h : Holds d v) :
    Rpc.labelled d = true ↔ v.field (codesOf "id") = some (.num [49]) ∧
      v.field (codesOf "jsonrpc") = some (.str (codesOf "2.0")) := by
  rw [Rpc.labelled, Bool.and_eq_true]
  by_cases ho : d.isObject = true
  · obtain ⟨xs,rfl⟩ := (doc_isObject h).mp ho
    apply and_congr
    · change (d.field Rpc.idKey).any (fun x => Ev.isNum x [49]) = true ↔
        (Json.obj xs).field (Rpc.idKey.map UInt8.toNat) = some (.num [49])
      have r := member_field h Rpc.idKey
      generalize d.field Rpc.idKey = a, (Json.obj xs).field (Rpc.idKey.map UInt8.toNat) = b at r ⊢
      cases r with
      | none => simp
      | some hr =>
        rename_i x y
        rw [Option.any_some, signer_number hr.1 hr.2]
        cases y <;> simp [isNum]
    · change (d.field Rpc.versionKey).any (fun x => x.strEq [50,46,48]) = true ↔
        (Json.obj xs).field (Rpc.versionKey.map UInt8.toNat) = some (.str [50,46,48])
      have r := member_field h Rpc.versionKey
      generalize d.field Rpc.versionKey = a, (Json.obj xs).field (Rpc.versionKey.map UInt8.toNat) = b at r ⊢
      cases r with
      | none => simp
      | some hr =>
        rename_i x y
        rw [Option.any_some, slice_strEq hr.1]
        cases y <;> simp [isStr]
  · have ha : d.isObject = false := Bool.eq_false_iff.mpr ho
    rw [no_field ha]
    cases v <;> try simp [Json.field]
    simp [(slice_kinds h).2.2.1] at ho

theorem A3_envelope {d : JsonDoc} {v : Json} (h : Holds d v) :
    (Rpc.labelled d && Rpc.uniqueKeys d.text.size [d]) = true ↔ Envelope d.text.size v := by
  rw [Bool.and_eq_true, labelled_ok h, keys_loop _ (ds := [d]) (vs := [v]) ⟨h, trivial⟩, Envelope, and_assoc]

/-- What `Rpc.payloadAnswer` gives on a slice that holds `v`, in terms of `v`. -/
private theorem payload_spec {d : JsonDoc} {v : Json} (h : Holds d v) :
    (Rpc.payloadAnswer d = .rpcError ↔ ∃ x, v.field (codesOf "error") = some x ∧ x ≠ .null) ∧
    ((∃ e, Rpc.payloadAnswer d = .result e) ↔
      (v.field (codesOf "error") = none ∨ v.field (codesOf "error") = some .null) ∧
        ∃ x, v.field (codesOf "result") = some x) ∧
    (∀ e, Rpc.payloadAnswer d = .result e → e.text = d.text ∧ ∃ x, v.field (codesOf "result") = some x ∧ Holds e x) := by
  by_cases ho : d.isObject = true
  · obtain ⟨kvs, rfl⟩ := (doc_isObject h).1 ho
    have fe := doc_field h Rpc.errorKey ascii_error
    have fr := doc_field h Rpc.resultKey ascii_result
    rw [codes_error, codes_result]
    cases he : d.field Rpc.errorKey with
    | none =>
      have hn := fe.1 he
      cases hr : d.field Rpc.resultKey with
      | none =>
        have hrn := fr.1 hr
        simp [Rpc.payloadAnswer, ho, he, hr, hn, hrn]
      | some r =>
        obtain ⟨ht, x, hx, hxr⟩ := fr.2 r hr
        simp [Rpc.payloadAnswer, ho, he, hr, hn, hx, ht, hxr]
    | some e =>
      obtain ⟨_, x, hx, hxe⟩ := fe.2 e he
      by_cases hnull : e.isNull = true
      · have hxn := (doc_isNull hxe).1 hnull
        subst hxn
        cases hr : d.field Rpc.resultKey with
        | none =>
          have hrn := fr.1 hr
          simp [Rpc.payloadAnswer, ho, he, hr, hnull, hx, hrn]
        | some r =>
          obtain ⟨ht, y, hy, hyr⟩ := fr.2 r hr
          simp [Rpc.payloadAnswer, ho, he, hr, hnull, hx, hy, ht, hyr]
      · have hxn : x ≠ .null := fun hh => hnull ((doc_isNull hxe).2 hh)
        simp [Rpc.payloadAnswer, ho, he, hnull, hx, hxn]
  · have hno : ∀ kvs, v ≠ .obj kvs := fun kvs hv => ho ((doc_isObject h).2 ⟨kvs, hv⟩)
    have hf : ∀ k, v.field k = none := by
      intro k; cases hfk : v.field k with
      | none => rfl
      | some x => obtain ⟨kvs, hv⟩ := field_obj hfk; exact absurd hv (hno kvs)
    simp [Rpc.payloadAnswer, ho, hf]

/-- `httpAnswer` gives an answer other than `unreachable` only from `envelopeAnswer` on an accepted
reply's scanned text. -/
private theorem httpAnswer_some {r : HttpReply} {A : Answer} (hA : A ≠ .unreachable) :
    httpAnswer r = A ↔ ∃ hs b d, r = .reply 200 hs b ∧ Rpc.encodingOk hs = true ∧ b.size ≤ answerCap ∧
      scanJson .answer b = some d ∧ (Rpc.labelled d && Rpc.uniqueKeys b.size [d]) = true ∧ Rpc.payloadAnswer d = A := by
  constructor
  · intro h
    cases r with
    | failed => simp [httpAnswer] at h; exact absurd h.symm hA
    | reply s hs b =>
      by_cases hs200 : s = 200
      · by_cases he : Rpc.encodingOk hs = true
        · by_cases hc : b.size ≤ answerCap
          · cases hd : scanJson .answer b with
            | none => simp [httpAnswer, hs200, he, hc, hd] at h; exact absurd h.symm hA
            | some d =>
              simp [httpAnswer, hs200, he, hc, hd] at h
              have ht := (scanJson_slice hd).1
              unfold Rpc.envelopeAnswer at h
              rw [ht] at h
              split at h
              · exact ⟨hs, b, d, by simp [hs200], he, hc, hd, by assumption, h⟩
              · exact absurd h.symm hA
          · simp [httpAnswer, hs200, he, hc] at h; exact absurd h.symm hA
        · simp [httpAnswer, hs200, he] at h; exact absurd h.symm hA
      · simp [httpAnswer, hs200] at h; exact absurd h.symm hA
  · rintro ⟨hs, b, d, rfl, he, hc, hd, hok, h⟩
    simp only [httpAnswer, he, hc, hd, Rpc.envelopeAnswer, (scanJson_slice hd).1, hok, ↓reduceIte, h]

/-- **R9.c / X13** (an RPC error). `httpAnswer` gives an RPC error exactly for a 200 reply with an
accepted encoding, at most `answerCap` bytes, that is a JSON text of the strict subset whose
`error` is present and not `null`, whatever its `result` (a non-null `error` wins, `false`
included). The envelope must pass A3. -/
theorem R9c_rpcError (r : HttpReply) :
    httpAnswer r = .rpcError ↔
      ∃ hs b v x, r = .reply 200 hs b ∧ EncodingOk hs ∧ b.size ≤ answerCap ∧ Text .answer b.toList v ∧
        Envelope b.size v ∧ v.field (codesOf "error") = some x ∧ x ≠ .null := by
  rw [httpAnswer_some (by simp)]
  constructor
  · rintro ⟨hs, b, d, rfl, he, hc, hd, hok, h⟩
    obtain ⟨ht, _, _, v, hv, hh⟩ := scanJson_slice hd
    have henv := (show (Rpc.labelled d && Rpc.uniqueKeys b.size [d]) = true ↔ Envelope b.size v by
      simpa only [ht] using A3_envelope hh).mp hok
    obtain ⟨x, hx, hxn⟩ := (payload_spec hh).1.1 h
    exact ⟨hs, b, v, x, rfl, (rpc_encodingOk hs).1 he, hc, hv, henv, hx, hxn⟩
  · rintro ⟨hs, b, v, x, rfl, he, hc, hv, henv, hx, hxn⟩
    obtain ⟨d, hd⟩ := (scanJson_spec .answer b).2 ⟨v, hv⟩
    obtain ⟨ht, _, _, v', hv', hh⟩ := scanJson_slice hd
    obtain rfl := text_unique hv hv'
    have hok := (show (Rpc.labelled d && Rpc.uniqueKeys b.size [d]) = true ↔ Envelope b.size v by
      simpa only [ht] using A3_envelope hh).mpr henv
    exact ⟨hs, b, d, rfl, (rpc_encodingOk hs).2 he, hc, hd, hok, (payload_spec hh).1.2 ⟨x, hx, hxn⟩⟩

/-- **R9.c / X13** (a result). `httpAnswer` gives a result exactly for a 200 reply with an
accepted encoding, at most `answerCap` bytes, that is a JSON text of the strict subset with
a valid A3 envelope, `result` present (`null` included) and `error` absent or `null`; the result is the slice of
`result`'s value in the reply's own bytes. Every other reply is
`unreachable` (the three constructors are exhaustive): a transport failure, a status other than
200, a refused encoding, more than `answerCap` bytes, a text outside the strict subset, a value
that is not an object, or neither `result` nor a non-null `error`. -/
theorem R9c_result (r : HttpReply) :
    (∃ d, httpAnswer r = .result d) ↔
      ∃ hs b v x, r = .reply 200 hs b ∧ EncodingOk hs ∧ b.size ≤ answerCap ∧ Text .answer b.toList v ∧
        Envelope b.size v ∧ (v.field (codesOf "error") = none ∨ v.field (codesOf "error") = some .null) ∧
        v.field (codesOf "result") = some x := by
  constructor
  · rintro ⟨e, h⟩
    obtain ⟨hs, b, d, rfl, he, hc, hd, hok, h⟩ := (httpAnswer_some (by simp)).1 h
    obtain ⟨ht, _, _, v, hv, hh⟩ := scanJson_slice hd
    have henv := (show (Rpc.labelled d && Rpc.uniqueKeys b.size [d]) = true ↔ Envelope b.size v by
      simpa only [ht] using A3_envelope hh).mp hok
    obtain ⟨herr, x, hx⟩ := (payload_spec hh).2.1.1 ⟨e, h⟩
    exact ⟨hs, b, v, x, rfl, (rpc_encodingOk hs).1 he, hc, hv, henv, herr, hx⟩
  · rintro ⟨hs, b, v, x, rfl, he, hc, hv, henv, herr, hx⟩
    obtain ⟨d, hd⟩ := (scanJson_spec .answer b).2 ⟨v, hv⟩
    obtain ⟨ht, _, _, v', hv', hh⟩ := scanJson_slice hd
    obtain rfl := text_unique hv hv'
    have hok := (show (Rpc.labelled d && Rpc.uniqueKeys b.size [d]) = true ↔ Envelope b.size v by
      simpa only [ht] using A3_envelope hh).mpr henv
    obtain ⟨e, h⟩ := (payload_spec hh).2.1.2 ⟨herr, x, hx⟩
    exact ⟨e, (httpAnswer_some (by simp)).2 ⟨hs, b, d, rfl, (rpc_encodingOk hs).2 he, hc, hd, hok, h⟩⟩

/-- **R9.c / X13** (the slice). The slice of a result holds `result`'s value in the reply's own bytes. The envelope passes A3. -/
theorem R9c_slice {r : HttpReply} {d : JsonDoc} (h : httpAnswer r = .result d) :
    ∃ hs v x, r = .reply 200 hs d.text ∧ Text .answer d.text.toList v ∧ Envelope d.text.size v ∧ v.field (codesOf "result") = some x ∧
      Holds d x := by
  obtain ⟨hs, b, d0, rfl, _, _, hd, hok, h⟩ := (httpAnswer_some (by simp)).1 h
  obtain ⟨ht0, _, _, v, hv, hh⟩ := scanJson_slice hd
  obtain ⟨ht, x, hx, hxd⟩ := (payload_spec hh).2.2 d h
  obtain rfl : d.text = b := ht.trans ht0
  refine ⟨hs, v, x, rfl, hv, ?_, hx, hxd⟩
  simpa only [ht0] using (A3_envelope hh).mp (by simpa only [ht0] using hok)

private theorem r9_null_receipt {d : JsonDoc} (h : Holds d .null) : readReceipt d = .absent := by
  have hn : d.isNull = true := (slice_kinds h).2.2.2.1
  simp [readReceipt, hn]

private theorem r9_fresh_receipt {env : FreshEnv} {ans : List Answer} {x : FreshEnd}
    {qs : List Question} {w j : Nat} {th : List UInt8} {d : JsonDoc}
    (h : freshCheckRun env ans = .done x qs w) (hj : qs[j]? = some (.receipt th))
    (hn : ans[j]? = some (.result d)) (hnull : Holds d .null) :
    ∃ v, x = .verdict v ∧ v.status = .unavailable ∧
      (v.reason = .providerUnreachable ∨ v.reason = .pruned) := by
  have hq : (freshCheckRun env ans).questions[j]? = some (.receipt th) := by rw [h]; exact hj
  obtain ⟨pre,s,_,ht,hr⟩ := r9_fresh_position hq hn
  have hrct : ∃ b, s.stage = .receipt b := by
    cases hs : s.stage <;> rw [hs] at ht <;> dsimp only at ht <;> try contradiction
    · rename_i _ i
      cases hi : i.stage <;> rw [hi] at ht <;> contradiction
    · exact ⟨_,rfl⟩
  obtain ⟨b,hb⟩ := hrct
  rw [hr] at h
  simp only [freshStep, hb, r9_null_receipt hnull, optReceipt] at h
  generalize ans.drop (j + 1) = as at h
  iterate 2
    rcases as with _ | ⟨z | _ | _, as⟩
    · contradiction
    case rpcError => simp only [drive, freshStep, freshFailed] at h; cases h; exact ⟨_,rfl,rfl,.inl rfl⟩
    case unreachable => simp only [drive, freshStep, freshFailed] at h; cases h; exact ⟨_,rfl,rfl,.inl rfl⟩
    simp only [drive, freshStep] at h
    split at h
    · simp only [freshFailed, drive] at h; cases h; exact ⟨_,rfl,rfl,.inl rfl⟩
  simp only [drive] at h
  cases h
  unfold freshVerdict
  repeat' split
  all_goals first | contradiction | simp

/-- **R9.d**. A null fresh receipt only permits an availability failure.
A missing block or failed request takes priority over pruning. -/
theorem R9d_fresh {env : FreshEnv} {ans : List Answer} {x : FreshEnd} {qs : List Question}
    {w j : Nat} {d : JsonDoc}
    (h : freshCheckRun env ans = .done x qs w) (hj : qs[j]? = some (.receipt env.txHash))
    (hn : ans[j]? = some (.result d)) (hnull : Holds d .null) :
    ∃ v, x = .verdict v ∧ v.status = .unavailable ∧
      (v.reason = .providerUnreachable ∨ v.reason = .pruned) := by
  exact r9_fresh_receipt h hj hn hnull

private theorem r9_follow {σ α : Type} (step : σ → Answer → Move σ α) (work : σ → Nat)
    (s : σ) (q : Question) (as : List Answer) (pre : List Question) (t : Question) :
    (drive step work (.ask q s) as (t :: pre.reverse)).questions[pre.length + 1]? = some q := by
  have h := r9_next step work s q as (pre ++ [t])
  simp at h
  exact h

private theorem r9_skip_locate {env : LocateEnv} {ans : List Answer} {j w : Nat}
    {ps ts rest : List Question} {th : List UInt8} {a : Answer} {x : LocateEnd}
    (h : locateRun env (ans.drop ps.length) = .done x ts w)
    (hv : ∀ v, x = .verdict v → rest = []) (hle : ps.length ≤ j)
    (hb : ((ps ++ ts) ++ rest)[j]? = some (.block .finalized false))
    (hj : ((ps ++ ts) ++ rest)[j+1]? = some (.receipt th)) (ha : ans[j]? = some a) :
    (ps ++ ts).length ≤ j := by
  apply Nat.le_of_not_gt
  intro hlt
  rw [List.getElem?_append_left hlt, List.getElem?_append_right hle] at hb
  rw [List.append_assoc, List.getElem?_append_right (by omega : ps.length ≤ j+1),
    show j+1-ps.length = j-ps.length+1 by omega] at hj
  have hq : (locateRun env (ans.drop ps.length)).questions[j - ps.length]? =
      some (.block .finalized false) := by rw [h]; exact hb
  have hdrop : (ans.drop ps.length)[j - ps.length]? = some a := by
    rw [List.getElem?_drop, Nat.add_sub_of_le hle, ha]
  obtain ⟨pre,s,hk,hs,hr⟩ := r9_locate_position hq hdrop
  have ht : s.stage = .head := by
    cases ht : s.stage <;> rw [ht] at hs <;> simp at hs <;> rfl
  have step : (∃ v t, locateStep s a = .done (.verdict v) t) ∨
      ∃ n t, locateStep s a = .ask (.block (.num n) true) t := by
    unfold locateStep
    cases a <;> try simp only [ht]
    all_goals repeat' first | split | dsimp only
    all_goals first | exact .inl ⟨_,_,rfl⟩ | exact .inr ⟨_,_,rfl⟩
  rw [hr] at h
  rcases step with ⟨v,t,he⟩ | ⟨n,t,he⟩
  · rw [he, drive] at h
    cases h
    rw [hv v rfl, List.append_nil, List.getElem?_eq_none (by simp [hk])] at hj
    cases hj
  · rw [he] at h
    have hn := r9_follow locateStep LocateState.work t (.block (.num n) true)
      ((ans.drop ps.length).drop (j - ps.length + 1)) pre (.block .finalized false)
    rw [h, SubRun.questions, hk] at hn
    have hlt' := (List.getElem?_eq_some_iff.mp hn).choose
    rw [List.getElem?_append_left hlt', hn] at hj
    cases hj

private theorem r9_verify_pair {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {r : Report} {qs : List Question}
    {w j : Nat} {th : List UInt8} {a : Answer}
    (h : verifyRun e doc st back ahead now ans = .done r qs w)
    (hj : qs[j+1]? = some (.receipt th)) (hb : qs[j]? = some (.block .finalized false))
    (ha : ans[j]? = some a) :
    ∃ (ps ts : List Question) (env : FreshEnv) (loc : Option Located) (fs : Facts) (x : FreshEnd) (u : Nat),
      qs = ps ++ ts ∧ ps.length ≤ j ∧ (loc.isSome = true ↔ e.kind = .evidenceBeforeFinality) ∧
      freshCheckRun env (ans.drop ps.length) = .done x ts u ∧
      (∀ v, x = .verdict v → r.chain = verdictReport e.kind loc v fs) := by
  have skip (ps : List Question) (cid w₀ : Nat) (y : IdentityEnd)
      (hid : identityRun cid e.network.genesisHash ans = .done y ps w₀)
      (tail : List Question) (he : qs = ps ++ tail) : ps.length ≤ j := by
    have hn : Question.block .finalized false ∉ ps := by
      have hi : Question.block .finalized false ∉ (identityOf cid e.network.genesisHash ans).questions := by
        unfold identityOf
        repeat' split
        all_goals simp [SubRun.questions]
      rw [← identity_spec, hid] at hi
      exact hi
    apply Nat.le_of_not_gt
    intro hlt
    rw [he, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hb
    exact hn (List.mem_iff_getElem.mpr ⟨j,hlt,Option.some.inj hb⟩)
  have short (he : qs.length ≤ j) : False := by
    rw [List.getElem?_eq_none he] at hb
    contradiction
  have fresh (inc loc env fs ps w₀)
      (hf : freshStage e inc st loc env fs ps w₀ ans doc = .done r qs w)
      (hle : ∀ ts, qs = ps ++ ts → ps.length ≤ j) :
      ∃ (ts : List Question) (x : FreshEnd) (u : Nat), qs = ps ++ ts ∧ ps.length ≤ j ∧
        freshCheckRun env (ans.drop ps.length) = .done x ts u ∧
        (∀ v, x = .verdict v → r.chain = verdictReport e.kind loc v fs) := by
    unfold freshStage at hf
    split at hf <;> try contradiction
    · rename_i v ts u ht
      cases hf
      exact ⟨ts,_,u,rfl,hle ts rfl,ht,by intro v' he; cases he; rfl⟩
    · rename_i b ts u ht
      split at hf <;> try contradiction
      cases hf
      exact ⟨ts,_,u,rfl,hle ts rfl,ht,by intro v he; contradiction⟩
  rw [machine_verify] at h
  unfold verifyOf at h
  cases ht : e.transaction <;> rw [ht] at h
  · cases h; exact (short (Nat.zero_le _)).elim
  cases hi : e.inclusion <;> rw [hi] at h
  · cases h; exact (short (Nat.zero_le _)).elim
  dsimp only at h
  split at h
  · cases h; exact (short (Nat.zero_le _)).elim
  split at h
  · cases h; exact (short (Nat.zero_le _)).elim
  split at h <;> try contradiction
  rename_i cid raw n i _ _ _ _
  split at h <;> try contradiction
  split at h <;> try contradiction
  · rename_i f ps w₀ hid
    cases h
    exact (short (skip _ cid _ _ hid [] (List.append_nil _).symm)).elim
  · rename_i ps w₀ hid
    cases h
    exact (short (skip _ cid _ _ hid [] (List.append_nil _).symm)).elim
  rename_i ps w₀ hid
  split at h
  · rename_i hk
    split at h
    · cases h
      exact (short (skip _ cid _ _ hid [] (List.append_nil _).symm)).elim
    split at h <;> try contradiction
    split at h <;> try contradiction
    · rename_i v ts u hl
      cases h
      have hle := skip _ cid _ _ hid ts rfl
      exact (short (r9_skip_locate (rest := []) hl (fun _ _ => rfl) hle
        (by simpa using hb) (by simpa using hj) ha)).elim
    · rename_i l ts u hl
      have hlk : (some l).isSome = true ↔ e.kind = .evidenceBeforeFinality := by simp [hk]
      obtain ⟨ys,x,z,he,hle,hf,hv⟩ := fresh _ _ _ _ _ _ h (by
        intro ys he
        have hle := skip _ cid _ _ hid (ts ++ ys) (by rw [he, List.append_assoc])
        exact r9_skip_locate (rest := ys) hl (by intro v he'; contradiction) hle
          (by rw [← he]; exact hb) (by rw [← he]; exact hj) ha)
      exact ⟨ps ++ ts,ys,_,_,_,x,z,he,hle,hlk,hf,hv⟩
  · rename_i hk
    have hlk : (none : Option Located).isSome = true ↔ e.kind = .evidenceBeforeFinality := by simp [hk]
    obtain ⟨ys,x,z,he,hle,hf,hv⟩ := fresh _ _ _ _ _ _ h (skip _ cid _ _ hid)
    exact ⟨ps,ys,_,_,_,x,z,he,hle,hlk,hf,hv⟩

/-- **R9.d**. The fresh receipt is the receipt question just after a
finalized head. When that answer is null, every kind of evidence gets
unavailable, even above the head. -/
theorem R9d {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {r : Report} {qs : List Question}
    {w j : Nat} {th : List UInt8} {d : JsonDoc}
    (h : verifyRun e doc st back ahead now ans = .done r qs w)
    (hj : qs[j + 1]? = some (.receipt th)) (hb : qs[j]? = some (.block .finalized false))
    (hn : ans[j + 1]? = some (.result d)) (hnull : Holds d .null) :
    r.chain.status = .unavailable ∧
    (r.chain.reason = some .providerUnreachable ∨ r.chain.reason = some .pruned) := by
  have hlt : j < ans.length := Nat.lt_trans (Nat.lt_succ_self _) (List.getElem?_eq_some_iff.mp hn).choose
  obtain ⟨ps,ts,env,loc,fs,x,u,he,hle,hk,hf,hv⟩ :=
    r9_verify_pair h hj hb (List.getElem?_eq_getElem hlt)
  have hle' : ps.length ≤ j + 1 := by omega
  rw [he, List.getElem?_append_right hle'] at hj
  have ha : (ans.drop ps.length)[j + 1 - ps.length]? = some (.result d) := by
    rw [List.getElem?_drop, Nat.add_sub_of_le hle', hn]
  obtain ⟨⟨s,why⟩,hx,hs,hr⟩ := r9_fresh_receipt hf hj ha hnull
  rw [hv _ hx]
  change s = .unavailable at hs
  subst s
  dsimp only at hr
  rcases hr with rfl | rfl <;> cases loc <;> simp [verdictReport, statusIs, withFacts]

private theorem report_inputs {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {r : Report} {qs : List Question} {w : Nat}
    (h : verifyRun e doc st back ahead now ans = .done r qs w) :
    (r.document = none ↔ doc = none) ∧ (qs ≠ [] → r.commitment.matched = true) := by
  rw [machine_verify] at h
  unfold verifyOf at h
  repeat' first | split at h | unfold freshStage at h | dsimp only at h
  all_goals cases h
  all_goals simp_all only [reportOf, Option.map_eq_none_iff, ne_eq, not_true_eq_false,
    Bool.not_eq_false, true_and, false_implies, implies_true]

private theorem r9_fresh_missing {env : FreshEnv} {ans : List Answer}
    {x : FreshEnd} {qs : List Question} {w j n : Nat} {d : JsonDoc}
    (h : freshCheckRun env ans = .done x qs w)
    (hj : qs[j]? = some (.block (.num n) false))
    (ha : ans[j]? = some (.result d)) (hn : readBlock d = .absent) :
    x = .verdict ⟨.unavailable, .providerUnreachable⟩ := by
  have hq : (freshCheckRun env ans).questions[j]? = some (.block (.num n) false) := by
    rw [h]; exact hj
  obtain ⟨pre,s,_,hs,he⟩ := r9_fresh_position hq ha
  rw [he] at h
  cases ht : s.stage <;> simp [ht] at hs
  · rename_i _ i
    cases hi : i.stage <;> simp [hi] at hs
    simp only [freshStep, ht, identityStep, hi, hn, Move.within, freshAfterIdentity, drive] at h
    cases h; rfl
  · simp only [freshStep, ht, hn, optBlock] at h
    generalize ans.drop (j+1) = tail at h
    cases tail with
    | nil => contradiction
    | cons a rest =>
      cases a <;> simp only [drive, freshStep, freshFailed] at h
      all_goals repeat' split at h
      all_goals try rw [drive] at h
      all_goals cases h
      all_goals first | rfl | (unfold freshVerdict; split <;> first | rfl | contradiction)

private theorem r9_invalid_outcome {r : Report} (hs : r.chain.status = .invalid) :
    outcome r.toResult = .invalid ∨ outcome r.toResult = .mismatch := by
  simp [outcome, Report.toResult, hs]

/-- **R9.e**. In every completed verification, if the numbered block
asked for after the finalized head and receipt is missing, the chain is
unavailable. The outcome is unavailable or an independent document mismatch.
No assumption about the heads, receipt, location or file kind. -/
theorem R9e {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {r : Report} {qs : List Question}
    {w p n : Nat} {th : List UInt8} {d : JsonDoc}
    (h : verifyRun e doc st back ahead now ans = .done r qs w)
    (hb : qs[p]? = some (.block .finalized false))
    (hj : qs[p + 1]? = some (.receipt th))
    (hk : qs[p + 2]? = some (.block (.num n) false))
    (ha : ans[p + 2]? = some (.result d)) (hnull : readBlock d = .absent) :
    r.chain.status = .unavailable ∧ r.chain.reason = some .providerUnreachable ∧
    (outcome r.toResult = .unavailable ∨ outcome r.toResult = .mismatch) := by
  have hlt : p < ans.length := by have := (List.getElem?_eq_some_iff.mp ha).choose; omega
  have hm := (report_inputs h).2 (by intro he; simp [he] at hb)
  obtain ⟨ps,ts,env,loc,fs,x,u,he,hle,_,hf,hv⟩ :=
    r9_verify_pair h hj hb (List.getElem?_eq_getElem hlt)
  have hle' : ps.length ≤ p + 2 := by omega
  rw [he, List.getElem?_append_right hle'] at hk
  have had : (ans.drop ps.length)[p + 2 - ps.length]? = some (.result d) := by
    rw [List.getElem?_drop, Nat.add_sub_of_le hle', ha]
  have hc := hv _ (r9_fresh_missing hf hk had hnull)
  have hs : r.chain.status = .unavailable := by rw [hc]; cases loc <;> rfl
  refine ⟨hs, by rw [hc]; cases loc <;> rfl, ?_⟩
  cases hd : documentDiffers r.document <;> simp [outcome, Report.toResult, hs, hm, hd]

private theorem r12_check {env : LocateEnv} {raw : List UInt8} {t : Transaction.Checked}
    (h : Transaction.check raw env.chainId env.sender20 (some env.expected) = .ok t) :
    t.raw = raw ∧ t.hash = Keccak.keccak256 raw ∧
      ∃ f who, Transaction.decodeTx raw = .ok (f, who) ∧ t.intent.nonce = f.nonce := by
  unfold Transaction.check at h
  split at h
  · contradiction
  rename_i f who hd
  repeat' split at h
  all_goals cases h
  exact ⟨rfl, rfl, f, who, hd, rfl⟩

private theorem r12_candidates (env : LocateEnv) (n : Nat) (os : List (List UInt8))
    (w : Nat) (cs : List Cand) (P : Cand → Prop)
    (add : ∀ raw t, Transaction.check raw env.chainId env.sender20 (some env.expected) = .ok t →
      t.intent.nonce = n → P ⟨t.raw, t.hash⟩)
    (good : ∀ c ∈ cs, P c) (hlen : cs.length ≤ siblings + 1) :
    match candidates env n os w cs with
    | .error k => k ≤ w + os.length
    | .ok (k, ds) => k ≤ w + os.length ∧ ds.length ≤ siblings + 1 ∧ ∀ c ∈ ds, P c := by
  induction os generalizing w cs with
  | nil => exact ⟨Nat.le_refl _, hlen, good⟩
  | cons o os ih =>
    rw [candidates, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm w os.length 1]
    by_cases bound : siblings < cs.length
    · rw [ite_eq_left bound]; exact ⟨by omega, hlen, good⟩
    rw [ite_eq_right bound, recover]
    cases h : Transaction.check o env.chainId env.sender20 (some env.expected) with
    | error err =>
      cases err with
      | noReason => exact Nat.le_add_right _ _
      | reason => exact ih _ _ good hlen
    | ok t =>
      dsimp only
      by_cases ha : t.intent.nonce = n ∧ cs.any (fun c => decide (c.hash = t.hash)) = false
      · rw [ite_eq_left ha]
        apply ih
        · simpa only [List.forall_mem_append, List.forall_mem_singleton] using
            And.intro good (add o t h ha.1)
        · simp; omega
      · rw [ite_eq_right ha]; exact ih _ _ good hlen

private theorem r12_scan (s : LocateState) (xs : List JsonDoc) (i w : Nat) (P : Cand → Prop)
    (add : ∀ raw t, Transaction.check raw s.env.chainId s.env.sender20 (some s.env.expected) = .ok t →
      t.intent.nonce = s.nonce → P ⟨t.raw, t.hash⟩) :
    match scanListed s xs i w with
    | .next => True
    | .verdict _ k | .refused k => k ≤ w + 2
    | .ask c _ k => k ≤ w + 2 ∧ P c := by
  induction xs generalizing i with
  | nil => trivial
  | cons d ds ih =>
    rw [scanListed]
    cases readListed d with
    | none => exact Nat.le_add_right _ _
    | some ls =>
      dsimp only
      by_cases skip : ls.sender ≠ s.senderLower ∨ ls.nonce < s.nonce
      · rw [ite_eq_left skip]; exact ih _
      rw [ite_eq_right skip]
      by_cases high : s.nonce < ls.nonce
      · rw [ite_eq_left high]; exact Nat.le_add_right _ _
      rw [ite_eq_right high]
      by_cases ty : ls.type ≠ 2
      · rw [ite_eq_left ty]; exact Nat.le_add_right _ _
      rw [ite_eq_right ty]
      cases ls.signed with
      | malformed | tooLong => exact Nat.le_add_right _ _
      | bytes raw =>
        simp only [recover]
        cases hd : Transaction.decodeTx raw with
        | error => exact Nat.le_succ _
        | ok pair =>
          obtain ⟨f, who⟩ := pair
          dsimp only
          by_cases pass : who ≠ s.env.sender20 ∨ f.nonce ≠ s.nonce
          · rw [ite_eq_left pass]; exact Nat.le_succ _
          rw [ite_eq_right pass]
          cases hc : Transaction.check raw s.env.chainId s.env.sender20 (some s.env.expected) with
          | error err => cases err <;> exact Nat.le_refl _
          | ok t =>
            refine ⟨Nat.le_refl _, add raw t hc ?_⟩
            -- The check decodes the same bytes that passed the nonce test.
            obtain ⟨_, _, f', who', hd', hn⟩ := r12_check hc
            rw [hd] at hd'
            cases hd'
            exact hn.trans (Decidable.byContradiction (fun h => pass (.inr h)))

private theorem r12_found {env : LocateEnv} {n : Nat} {l : Located} {qs : List Question}
    {w : Nat} (P : Cand → Prop)
    (add : ∀ raw t, Transaction.check raw env.chainId env.sender20 (some env.expected) = .ok t →
      t.intent.nonce = n → P ⟨t.raw, t.hash⟩)
    (s : LocateState) (he : s.env = env) (hn : s.nonce = n) (cs : List Cand)
    (good : ∀ c ∈ cs, P c) (ans : List Answer)
    (h : drive locateStep LocateState.work (nextCandidate s cs) ans [] = .done (.found l) qs w) :
    P ⟨l.raw, l.txHash⟩ := by
  -- Keep the predicate on every candidate that can still become the result.
  let ok : Move LocateState LocateEnd → Prop
    | .ask _ t => t.env = env ∧ t.nonce = n ∧
        match t.stage with
        | .byReceipt c rest | .byBlock c rest _ => P c ∧ ∀ d ∈ rest, P d
        | .found c .. => P c
        | _ => True
    | .done (.found x) _ => P ⟨x.raw, x.txHash⟩
    | _ => True
  have next (t : LocateState) (ht : t.env = env) (hu : t.nonce = n)
      (ds : List Cand) (hd : ∀ d ∈ ds, P d) : ok (nextCandidate t ds) := by
    cases ds <;> simp [nextCandidate, ok, ht, hu] at hd ⊢
    exact hd
  have step (q : Question) (t : LocateState) (a : Answer) (hp : ok (.ask q t)) :
      ok (locateStep t a) := by
    obtain ⟨ht, hu, hp⟩ := hp
    cases a with
    | result d =>
      simp only [locateStep]
      cases hs : t.stage <;> rw [hs] at hp <;> dsimp only at hp ⊢
      case search n' hi =>
        split
        · trivial
        · trivial
        rename_i b _
        have hz := r12_scan t b.transactions 0 t.work P (by rw [ht, hu]; exact add)
        generalize scanListed t b.transactions 0 t.work = z at hz ⊢
        cases z with
        | ask => exact ⟨ht, hu, hz.2⟩
        | next => dsimp only; split; exact ⟨ht, hu, trivial⟩; trivial
        | _ => trivial
      all_goals
        repeat' first | split | dsimp only
        all_goals first
          | exact next t ht hu _ hp.2
          | exact ⟨ht, hu, hp⟩
          | exact ⟨ht, hu, trivial⟩
          | exact hp.1
          | exact hp
          | trivial
    | _ => trivial
  have start := next s he hn cs good
  generalize nextCandidate s cs = m at h start
  suffices ∀ (as : List Answer) (u : Move LocateState LocateEnd) (acc : List Question),
      ok u → drive locateStep LocateState.work u as acc = .done (.found l) qs w →
      P ⟨l.raw, l.txHash⟩ from this ans m [] start h
  intro as
  induction as with
  | nil =>
    intro u acc hu hd
    cases u <;> cases hd
    exact hu
  | cons a as ih =>
    intro u acc hu hd
    cases u with
    | ask q t => exact ih _ (q :: acc) (step q t a hu) hd
    | done => cases hd; exact hu
    | refused => contradiction

/-- **R10.** Whatever locate returns passes the local check with the same chain id, sender and
expected payload; its nonce is that of the file's own transaction as the first check reads it
from the signed bytes ; its hash is the Keccak-256 of its bytes. -/
theorem R10 {env : LocateEnv} {ans : List Answer} {l : Located} {qs : List Question} {w : Nat}
    (h : locateRun env ans = .done (.found l) qs w) :
    ∃ first t, Transaction.check env.raw env.chainId env.sender20 (some env.expected) = .ok first ∧
      Transaction.check l.raw env.chainId env.sender20 (some env.expected) = .ok t ∧
      t.intent.nonce = first.intent.nonce ∧ l.txHash = t.hash ∧ t.hash = Keccak.keccak256 l.raw := by
  unfold locateRun locateStart at h
  rw [recover] at h
  cases hf : Transaction.check env.raw env.chainId env.sender20 (some env.expected) with
  | error err => cases err <;> simp [hf, drive] at h
  | ok first =>
    let P := fun c : Cand => ∃ t, Transaction.check c.raw env.chainId env.sender20 (some env.expected) = .ok t ∧
      t.intent.nonce = first.intent.nonce ∧ c.hash = t.hash ∧ t.hash = Keccak.keccak256 c.raw
    have add (raw t) (hc : Transaction.check raw env.chainId env.sender20 (some env.expected) = .ok t)
        (hn : t.intent.nonce = first.intent.nonce) : P ⟨t.raw, t.hash⟩ := by
      obtain ⟨hr, hh, _⟩ := r12_check hc
      exact ⟨t, by dsimp only; rw [hr, hc], hn, rfl, by dsimp only; rw [hr, hh]⟩
    have hc := r12_candidates env first.intent.nonce (env.others.take (2 * siblings)) 1
      [⟨first.raw, first.hash⟩] P add (by simpa using add env.raw first hf rfl) (by simp)
    simp only [hf, Nat.zero_add] at h
    split at h
    · rw [drive] at h; contradiction
    rename_i k cs hcs
    rw [hcs] at hc
    obtain ⟨t, ht⟩ := r12_found P add _ rfl rfl cs hc.2.2 ans h
    exact ⟨first, t, rfl, ht⟩

/-- **R11** (verify). A `pending_record_backup` never gets a confirmed outcome, and its exit
code is not 0. -/
theorem R11_verify {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {r : Report} {qs : List Question} {w : Nat}
    (h : verifyRun e doc st back ahead now ans = .done r qs w) (hk : e.kind = .pendingRecordBackup) :
    ¬ Confirmed (outcome r.toResult) ∧ exitOf (outcome r.toResult) ≠ 0 := by
  have ready : r.evidenceReady = false := by
    rw [machine_verify] at h
    simp only [verifyOf, hk, reduceCtorEq, ↓reduceIte, freshStage] at h
    repeat' split at h
    all_goals cases h
    all_goals simp [reportOf, hk]
  simp only [outcome, Report.toResult, ready, Bool.and_false, Bool.not_false, ↓reduceIte]
  repeat' split
  all_goals simp [Confirmed, exitOf]

private theorem r12_move_result (i : Inputs) (u : List UInt8) (e : Evidence)
    (m : Move VerifyState Report) (es : List Event) (acc : List Question)
    {e' : Evidence} {r : Report}
    (h : runFrom (verifyMove i u e m).1 (verifyMove i u e m).2 es = some (.result e' r)) :
    e' = e ∧ ∃ qs w, drive verifyStep VerifyState.work m
      (es.map (fun ev => match ev with | .answer a => a | _ => .unreachable)) acc = .done r qs w := by
  induction es generalizing m acc with
  | nil =>
    cases m <;> simp [verifyMove, finishWith, runFrom, resultEnding] at h
    split at h <;> cases h
    exact ⟨rfl,_,_,rfl⟩
  | cons ev es ih =>
    cases m with
    | refused => simp [verifyMove, finishWith, runFrom] at h
    | done =>
      simp only [verifyMove, finishWith, runFrom, resultEnding] at h
      split at h <;> cases h
      exact ⟨rfl,_,_,rfl⟩
    | ask q v =>
      simp only [verifyMove, runFrom, step] at h
      simp only [List.map_cons, drive]
      exact ih _ (q :: acc) h

/-- **R11** (the command). When the run ends with a result for a `pending_record_backup` (the
kind of the evidence validated from the file), the exit code is not 0 and the outcome printed is
none of the confirmed ones. -/
theorem R11_run {i : Inputs} {evs : List Event} {e : Evidence} {r : Report}
    (h : run i evs = some (.result e r)) (hk : e.kind = .pendingRecordBackup) :
    (render (.result e r)).exit ≠ 0 ∧ ¬ Confirmed (outcome r.toResult) := by
  -- Follow file actions up to beginVerify, then use the verify fold on the remaining events.
  let yields (p : State × Action) := ∀ es, runFrom p.1 p.2 es = some (.result e r) →
    (render (.result e r)).exit ≠ 0 ∧ ¬ Confirmed (outcome r.toResult)
  have finish (a : Args) (doc st ans)
      (hv : ∃ qs w, verifyRun e doc st a.back a.ahead i.now ans = .done r qs w) :
      (render (.result e r)).exit ≠ 0 ∧ ¬ Confirmed (outcome r.toResult) :=
    by obtain ⟨_, _, hd⟩ := hv; exact (R11_verify hd hk).symm
  have beginV (a ev doc st) : yields (beginVerify i a ev doc st) := by
    intro es he
    unfold beginVerify at he
    cases hm : verifyStart ev doc st a.back a.ahead i.now <;> rw [hm] at he
    · rename_i q v
      dsimp only at he
      cases hc : rpcClass a.rpc <;> rw [hc] at he
      case refuse => simp [finishWith, runFrom] at he
      case ask =>
        obtain ⟨rfl, qs, w, hd⟩ := r12_move_result i a.rpc ev (.ask q v) es [] he
        refine finish a doc st (es.map (fun ev => match ev with | .answer b => b | _ => .unreachable)) ⟨qs, w, ?_⟩
        rw [verifyRun, hm]
        exact hd
      case unreachable =>
        dsimp only at he
        cases hs : verifyStep v .unreachable <;> simp [hs, finishWith, runFrom] at he
        unfold resultEnding at he
        split at he <;> cases he
        apply finish a doc st [.unreachable]
        simp [verifyRun, hm, drive, hs]
    · simp only [finishWith, runFrom, resultEnding] at he
      split at he <;> cases he
      exact finish a doc st [] (by simp [verifyRun, hm, drive])
    · simp [finishWith, runFrom] at he
  have refused (why : Refusal) : yields (finishWith i (.refused why)) := by
    simp [yields, finishWith, runFrom]
  have file (s : State) (act : Action) (ha : (∃ p, act = .readFile p) ∨ (∃ p, act = .hashFile p))
      (next : ∀ ev, yields (step s ev)) : yields (s,act) := by
    intro es
    rcases ha with ⟨p,rfl⟩ | ⟨p,rfl⟩ <;> cases es with
    | nil => intro he; contradiction
    | cons ev es => exact next ev es
  have val (a j doc sj) : yields (validateThen i a j doc sj) := by
    unfold validateThen
    split
    · simp [yields, finishWith, runFrom]
    split
    · split
      · exact refused _
      · exact beginV _ _ _ _
    · exact beginV _ _ _ _
  have docStep (a j doc) : yields (afterDocument i a j doc) := by
    unfold afterDocument
    split
    · split
      · simp [yields, finishWith, runFrom]
      apply file _ _ (.inl ⟨_,rfl⟩)
      intro ev
      simp only [step]
      repeat' first | exact val _ _ _ _ | exact refused _ | split | simp [yields, finishWith, runFrom]
    · exact val _ _ _ _
  have evidence (a j) : yields (afterEvidence i a j) := by
    simp only [afterEvidence]
    split
    · apply file _ _ (.inr ⟨_,rfl⟩)
      intro ev
      simp only [step]
      split
      · exact docStep _ _ _
      · exact refused _
    · repeat' first | exact docStep _ _ _ | exact refused _ | split
  have initial : yields (start i) := by
    unfold start
    split
    · simp [yields, finishWith, runFrom]
    · simp [yields, finishWith, runFrom]
    apply file _ _ (.inl ⟨_,rfl⟩)
    intro ev
    simp only [step]
    repeat' first | exact evidence _ _ | exact refused _ | split
  exact initial evs h

private theorem r12_full_append (ps qs : List Question) :
    fullHeights (ps ++ qs) = fullHeights ps ++ fullHeights qs := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    cases q with
    | block tag full => cases tag <;> cases full <;> simp [fullHeights, ih]
    | _ => exact ih

private theorem r12_full_mem {qs : List Question} {n : Nat} :
    Question.block (.num n) true ∈ qs → n ∈ fullHeights qs := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.mem_cons]
    rintro (rfl | h)
    · exact List.mem_cons_self
    cases q with
    | block tag full =>
      cases tag <;> cases full <;> first | exact ih h | exact List.mem_cons_of_mem _ (ih h)
    | _ => exact ih h

private theorem r12_ask (q : Question) (s : LocateState) (a : Answer) (as : List Answer) :
    drive locateStep LocateState.work (.ask q s) (a :: as) [] =
      after [q] 0 (drive locateStep LocateState.work (locateStep s a) as []) := by
  suffices ∀ (m : Move LocateState LocateEnd) (acc : List Question),
      drive locateStep LocateState.work m as (acc ++ [q]) =
        after [q] 0 (drive locateStep LocateState.work m as acc) by
    rw [drive]
    exact this _ []
  induction as with
  | nil => intro m acc; cases m <;> simp [drive, after]
  | cons b bs ih =>
    intro m acc
    cases m with
    | ask q' t => exact ih (locateStep t b) (q' :: acc)
    | _ => simp [drive, after]

private theorem r12_after (q : Question) (r : SubRun LocateEnd) :
    (after [q] 0 r).questions = q :: r.questions ∧ (after [q] 0 r).work = r.work := by
  cases r <;> simp [after, SubRun.questions, SubRun.work]

private theorem r12_receipts (s : LocateState) (cs : List Cand) (ans : List Answer) :
    let r := drive locateStep LocateState.work (nextCandidate s cs) ans []
    (r.questions.takeWhile (fun q => !isNonce q) |>.filter isReceipt).length ≤ cs.length ∧
    ∃ ps : List Question, ps.length ≤ 2 * cs.length ∧ fullHeights ps = [] ∧
      ((r.questions = ps ∧ r.work = s.work) ∨
       (let t := drive locateStep LocateState.work (nextCandidate s []) (ans.drop ps.length) []
        r.questions = ps ++ t.questions ∧ r.work = t.work)) := by
  -- The prefix ps contains at most a receipt and a block per candidate.
  -- If the run continues, the nonce question uses the next unconsumed answer.
  induction cs generalizing ans with
  | nil =>
    refine ⟨?_, [], Nat.le_refl _, rfl, .inr ⟨rfl, rfl⟩⟩
    cases ans with
    | nil => exact Nat.le_refl _
    | cons => simp [nextCandidate, r12_ask, r12_after, isNonce]
  | cons c cs ih =>
    have skip (stage) : nextCandidate { s with stage := stage } cs = nextCandidate s cs := by
      cases cs <;> rfl
    cases ans with
    | nil =>
      exact ⟨by simp [nextCandidate, drive, SubRun.questions, isNonce, List.filter_cons, isReceipt],
        [.receipt c.hash], by simp; omega, rfl, .inl ⟨rfl, rfl⟩⟩
    | cons a as =>
      simp only [nextCandidate, r12_ask, r12_after, List.takeWhile_cons, isNonce, Bool.not_false,
        ↓reduceIte, List.filter_cons, isReceipt, List.length_cons, Nat.succ_le_succ_iff]
      cases a with
      | result d =>
        simp only [locateStep]
        cases readReceipt d with
        | absent =>
          rw [skip]
          obtain ⟨hl, ps, hp, hf, he⟩ := ih as
          exact ⟨hl, .receipt c.hash :: ps, by simp; omega, hf, by simpa [nextCandidate] using he⟩
        | ok rc =>
          cases as with
          | nil =>
            exact ⟨Nat.zero_le _, [.receipt c.hash, .block (.num rc.blockNumber) false],
              by simp; omega, rfl, .inl ⟨rfl, rfl⟩⟩
          | cons b bs =>
            simp only [r12_ask, r12_after, List.takeWhile_cons, Bool.not_false, ↓reduceIte,
              List.filter_cons, isReceipt, Bool.false_eq_true]
            have tail := ih bs
            cases b with
            | result e =>
              simp only [locateStep]
              cases readBlock e with
              | malformed | absent =>
                simp only [unavailableBy, drive]
                exact ⟨Nat.zero_le _, [.receipt c.hash, .block (.num rc.blockNumber) false],
                  by simp; omega, rfl, .inl ⟨rfl, rfl⟩⟩
              | ok blk =>
                dsimp only
                split
                · rw [drive]
                  exact ⟨Nat.zero_le _, [.receipt c.hash, .block (.num rc.blockNumber) false],
                    by simp; omega, rfl, .inl ⟨rfl, rfl⟩⟩
                rw [skip]
                obtain ⟨hl, ps, hp, hf, he⟩ := tail
                exact ⟨hl, .receipt c.hash :: .block (.num rc.blockNumber) false :: ps,
                  by simp; omega, hf, by simpa [nextCandidate] using he⟩
            | _ =>
              simp only [locateStep, unavailableBy, drive]
              exact ⟨Nat.zero_le _, [.receipt c.hash, .block (.num rc.blockNumber) false],
                by simp; omega, rfl, .inl ⟨rfl, rfl⟩⟩
        | malformed =>
          simp only [unavailableBy, drive]
          exact ⟨Nat.zero_le _, [.receipt c.hash],
            by simp; omega, rfl, .inl ⟨rfl, rfl⟩⟩
      | _ =>
        simp only [locateStep, unavailableBy, drive]
        exact ⟨Nat.zero_le _, [.receipt c.hash],
          by simp; omega, rfl, .inl ⟨rfl, rfl⟩⟩

private theorem r12_last_receipt (s : LocateState) (c : Cand) (n : Nat) (bh : List UInt8)
    (i t : Nat) (ans : List Answer) :
    let r := drive locateStep LocateState.work (.ask (.receipt c.hash)
      { s with stage := .found c n bh i t }) ans []
    r.questions = [.receipt c.hash] ∧ r.work = s.work := by
  cases ans with
  | nil => exact ⟨rfl, rfl⟩
  | cons a as =>
    rw [drive]
    cases a <;> simp only [locateStep]
    all_goals repeat' split
    all_goals simp [unavailableBy, drive, SubRun.questions, SubRun.work]

private theorem r12_search (s : LocateState) (n hi : Nat) (ans : List Answer) (hle : n ≤ hi) :
    let r := drive locateStep LocateState.work (.ask (.block (.num n) true)
      { s with stage := .search n hi }) ans []
    r.work ≤ s.work + 2 ∧ ∃ m, fullHeights r.questions = List.range' n m ∧
      n + m ≤ hi + 1 ∧ r.questions.length ≤ m + 1 := by
  -- Only a scan returning next can ask another full block. It leaves work unchanged.
  induction ans generalizing n with
  | nil => exact ⟨Nat.le_add_right _ _, 1, rfl, Nat.succ_le_succ hle, Nat.le_succ _⟩
  | cons a as ih =>
    simp only [r12_ask, r12_after, fullHeights, List.length_cons]
    have stop (w : Nat) (hw : w ≤ s.work + 2) :
        w ≤ s.work + 2 ∧ ∃ m, n :: fullHeights [] = List.range' n m ∧ n + m ≤ hi + 1 ∧
          ([] : List Question).length + 1 ≤ m + 1 :=
      ⟨hw, 1, rfl, Nat.succ_le_succ hle, by decide⟩
    cases a with
    | result d =>
      simp only [locateStep]
      cases readFullBlock d with
      | ok b =>
        dsimp only
        have hs := r12_scan { s with stage := .search n hi } b.transactions 0 s.work
          (fun _ => True) (by intros; trivial)
        generalize scanListed { s with stage := .search n hi } b.transactions 0 s.work = z at hs ⊢
        cases z with
        | next =>
          dsimp only
          split
          · rename_i lt
            obtain ⟨hw, m, hm, hb, hl⟩ := ih (n + 1) lt
            exact ⟨hw, m+1, congrArg (n :: ·) hm, by omega, Nat.succ_le_succ hl⟩
          · rw [unavailableBy, drive]; exact stop _ (Nat.le_add_right _ _)
        | ask c i w =>
          dsimp only
          have hf := r12_last_receipt { s with work := w } c n b.hash i b.timestamp as
          rw [hf.1, hf.2]
          exact ⟨hs.1, 1, rfl, Nat.succ_le_succ hle, Nat.le_refl _⟩
        | verdict _ w | refused w =>
          simp only [drive]; exact stop w hs
      | _ => simp only [unavailableBy, drive]; exact stop _ (Nat.le_add_right _ _)
    | _ => simp only [locateStep, unavailableBy, drive]; exact stop _ (Nat.le_add_right _ _)

private theorem r12_nonce (s : LocateState) (ans : List Answer) :
    let r := drive locateStep LocateState.work (nextCandidate s []) ans []
    let lo := max 1 (s.env.statedNumber - s.env.back)
    r.work ≤ s.work + 2 ∧ ∃ m, fullHeights r.questions = List.range' lo m ∧
      r.questions.length ≤ m + 3 ∧
      (0 < m → ∃ d hb, r.questions[1]? = some (.block .finalized false) ∧
        ans[1]? = some (.result d) ∧ readBlock d = .ok hb ∧
        lo + m ≤ min hb.number (s.env.statedNumber + s.env.ahead) + 1 ∧
        ∀ (k n : Nat), r.questions[k]? = some (.block (.num n) true) → 1 < k) := by
  cases ans with
  | nil => exact ⟨Nat.le_add_right _ _, 0, rfl, by simp [nextCandidate, drive, SubRun.questions], by simp⟩
  | cons a as =>
    simp only [nextCandidate, r12_ask, r12_after]
    cases a with
    | result v =>
      simp only [locateStep]
      split
      · rw [unavailableBy, drive]; exact ⟨Nat.le_add_right _ _, 0, rfl, by simp [SubRun.questions], by simp⟩
      split
      · rw [unavailableBy, drive]; exact ⟨Nat.le_add_right _ _, 0, rfl, by simp [SubRun.questions], by simp⟩
      cases as with
      | nil => exact ⟨Nat.le_add_right _ _, 0, rfl, by simp [drive, SubRun.questions], by simp⟩
      | cons b bs =>
        simp only [r12_ask, r12_after]
        cases b with
        | result d =>
          simp only [locateStep]
          cases hread : readBlock d with
          | ok hb =>
            dsimp only
            split
            · rename_i hle
              obtain ⟨hw, m, hm, hbound, hl⟩ := r12_search s _ _ bs hle
              refine ⟨hw, m, hm, Nat.succ_le_succ (Nat.succ_le_succ hl), fun _ =>
                ⟨d, hb, rfl, rfl, hread, hbound, ?_⟩⟩
              intro k n hk
              cases k with
              | zero => cases hk
              | succ k => cases k with
                | zero => cases hk
                | succ => omega
            · rw [unavailableBy, drive]; exact ⟨Nat.le_add_right _ _, 0, rfl, by simp [SubRun.questions], by simp⟩
          | _ =>
            simp only [unavailableBy, drive]
            exact ⟨Nat.le_add_right _ _, 0, rfl, by simp [SubRun.questions], by simp⟩
        | _ =>
          simp only [locateStep, unavailableBy, drive]
          exact ⟨Nat.le_add_right _ _, 0, rfl, by simp [SubRun.questions], by simp⟩
    | _ =>
      simp only [locateStep, unavailableBy, drive]
      exact ⟨Nat.le_add_right _ _, 0, rfl, by simp [SubRun.questions], by simp⟩

private theorem r12_locate (env : LocateEnv) (ans : List Answer) :
    let r := locateRun env ans
    let lo := max 1 (env.statedNumber - env.back)
    r.work ≤ 35 ∧ r.questions.length ≤ 38 + env.back + env.ahead ∧
      ((r.questions.takeWhile (fun q => !isNonce q)).filter isReceipt).length ≤ 17 ∧
      ∃ m, fullHeights r.questions = List.range' lo m ∧ m ≤ env.back + env.ahead + 1 ∧
        (0 < m → ∃ (j : Nat) (d : JsonDoc) (hb : Block), r.questions[j]? = some (.block .finalized false) ∧
          ans[j]? = some (.result d) ∧ readBlock d = .ok hb ∧
          lo + m ≤ min hb.number (env.statedNumber + env.ahead) + 1 ∧
          ∀ (k n : Nat), r.questions[k]? = some (.block (.num n) true) → j < k) := by
  simp only [locateRun, locateStart, recover]
  cases hf : Transaction.check env.raw env.chainId env.sender20 (some env.expected) with
  | error err =>
    cases err <;> simp only [drive] <;>
      exact ⟨by simp [SubRun.work], Nat.zero_le _, Nat.zero_le _, 0, rfl, Nat.zero_le _, by simp⟩
  | ok first =>
    have hc := r12_candidates env first.intent.nonce (env.others.take (2 * siblings)) 1
      [⟨first.raw, first.hash⟩] (fun _ => True) (by intros; trivial) (by simp) (by simp)
    have ht : (env.others.take (2 * siblings)).length ≤ 32 := by simp [siblings]; omega
    dsimp only
    split
    · rename_i k hcs
      rw [hcs] at hc
      dsimp only at hc
      rw [drive]
      exact ⟨show k ≤ 35 by omega, Nat.zero_le _, Nat.zero_le _, 0, rfl, Nat.zero_le _, by simp⟩
    rename_i k cs hcs
    rw [hcs] at hc
    obtain ⟨hw, hlen, _⟩ := hc
    change cs.length ≤ 17 at hlen
    let s : LocateState := ⟨k, env, env.sender.map lowerAscii, first.intent.nonce, .nonce⟩
    obtain ⟨hr, ps, hp, hf, he⟩ := r12_receipts s cs ans
    rcases he with ⟨hq, he⟩ | ⟨hq, he⟩
    · refine ⟨by rw [he]; change k ≤ 35; omega, ?_, Nat.le_trans hr hlen, 0, ?_, Nat.zero_le _, by simp⟩
      · rw [hq]; omega
      · rw [hq, hf]; rfl
    obtain ⟨hw', m, hm, hl, head⟩ := r12_nonce s (ans.drop ps.length)
    have bound : m ≤ env.back + env.ahead + 1 := by
      by_cases h : 0 < m
      · obtain ⟨_, _, _, _, _, hb, _⟩ := head h
        dsimp only [s] at hb
        omega
      · omega
    refine ⟨by rw [he]; exact Nat.le_trans hw' (show k + 2 ≤ 35 by omega), ?_, Nat.le_trans hr hlen, ?_⟩
    · rw [hq, List.length_append]
      omega
    · refine ⟨m, ?_, bound, fun h => ?_⟩
      · rw [hq, r12_full_append, hf, List.nil_append, hm]
      obtain ⟨d, hb, hj, ha, hread, hbnd, hbefore⟩ := head h
      -- In the suffix the head is at index 1, immediately after the nonce.
      rw [List.getElem?_drop] at ha
      refine ⟨ps.length + 1, d, hb, ?_, ha, hread, hbnd, ?_⟩
      · rw [hq, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hj]
      intro j n hqj
      rw [hq] at hqj
      by_cases hlt : j < ps.length
      · rw [List.getElem?_append_left hlt] at hqj
        have hmem := r12_full_mem (List.mem_of_getElem? hqj)
        simp [hf] at hmem
      rw [List.getElem?_append_right (by omega)] at hqj
      have := hbefore _ _ hqj
      omega

private theorem r12_identity (cid : Nat) (g : Option (List UInt8)) (ans : List Answer) :
    let r := identityOf cid g ans
    r.questions.length ≤ 2 ∧ fullHeights r.questions = [] := by
  unfold identityOf
  repeat' first | exact ⟨Nat.le_refl _, rfl⟩ | exact ⟨Nat.le_succ _, rfl⟩ | split

private theorem r12_fresh (env : FreshEnv) (ans : List Answer) :
    let r := freshCheckRun env ans
    r.work = 1 ∧ r.questions.length ≤ 6 ∧ fullHeights r.questions = [] := by
  have take (k : Nat) : fullHeights ((freshFour env).take k) = [] := by
    rcases k with _ | _ | _ | _ | k <;> simp [freshFour, fullHeights]
  rw [fresh_spec]
  unfold freshOf
  split
  · exact ⟨rfl, Nat.zero_le _, rfl⟩
  · exact ⟨rfl, Nat.zero_le _, rfl⟩
  split
  · exact ⟨rfl, Nat.zero_le _, rfl⟩
  have hi := r12_identity env.chainId env.genesis ans
  generalize identityOf env.chainId env.genesis ans = r at hi ⊢
  cases r with
  | done x qs w =>
    change qs.length ≤ 2 ∧ fullHeights qs = [] at hi
    cases x with
    | pass =>
      dsimp only
      split
      all_goals
        refine ⟨rfl, ?_, ?_⟩
        · simp only [SubRun.questions, List.length_append, List.length_take,
            show (freshFour env).length = 4 by rfl]
          omega
        · simp only [SubRun.questions, r12_full_append, hi.2, List.nil_append]
          first | exact take _ | rfl
    | _ => exact ⟨rfl, Nat.le_trans hi.1 (by decide), hi.2⟩
  | _ => exact ⟨rfl, Nat.le_trans hi.1 (by decide), hi.2⟩

private theorem r12_verify (e : Evidence) (doc : Option Document) (st : Option (List StatedTime))
    (back ahead : Nat) (now : Moment) (ans : List Answer) :
    let r := verifyRun e doc st back ahead now ans
    (r.work ≤ 36 ∧ (e.kind ≠ .evidenceBeforeFinality → r.work ≤ 1)) ∧
    (∃ lo m, fullHeights r.questions = List.range' lo m ∧ m ≤ back + ahead + 1) ∧
    (r.questions.length ≤ 46 + back + ahead ∧
      (e.kind ≠ .evidenceBeforeFinality → r.questions.length ≤ 8)) := by
  -- Bound identity and any locate run together. The optional fresh stage adds
  -- at most one check and six questions, preserving the full heights.
  let fits := fun (ps : List Question) (w : Nat) =>
    w ≤ 35 ∧ ps.length ≤ 40 + back + ahead ∧
    (e.kind ≠ .evidenceBeforeFinality → w = 0 ∧ ps.length ≤ 2) ∧
    ∃ lo m, fullHeights ps = List.range' lo m ∧ m ≤ back + ahead + 1
  let ok := fun (r : SubRun Report) => ∃ ps w, fits ps w ∧ r.work ≤ w + 1 ∧
    r.questions.length ≤ ps.length + 6 ∧ fullHeights r.questions = fullHeights ps
  have small {ps : List Question} {w : Nat} (hw : w = 0) (hl : ps.length ≤ 2)
      (hf : fullHeights ps = []) : fits ps w :=
    ⟨by omega, by omega, fun _ => ⟨hw, hl⟩, 0, 0, hf, Nat.zero_le _⟩
  have stop (r : SubRun Report) (hp : fits r.questions r.work) : ok r :=
    ⟨_, _, hp, Nat.le_succ _, Nat.le_add_right _ _, rfl⟩
  have fresh (inc loc env fs ps w) (hp : fits ps w) :
      ok (freshStage e inc st loc env fs ps w ans doc) := by
    have hc := r12_fresh env (ans.drop ps.length)
    unfold freshStage
    generalize freshCheckRun env (ans.drop ps.length) = z at hc ⊢
    cases z
    case' done x qs u => cases x
    all_goals
      simp only [SubRun.work, SubRun.questions] at hc
      dsimp only
      try split
      all_goals
        refine ⟨ps, w, hp, ?_, ?_, ?_⟩
        · simp [SubRun.work, hc.1]
        · simp only [SubRun.questions, List.length_append]; omega
        · simp [SubRun.questions, r12_full_append, hc.2.2]
  suffices h : ok (verifyRun e doc st back ahead now ans) by
    obtain ⟨ps, w, ⟨hw, hl, hn, lo, m, hm, hb⟩, hw', hl', hf⟩ := h
    refine ⟨⟨by omega, ?_⟩, ⟨lo, m, hf.trans hm, hb⟩, by omega, ?_⟩
    all_goals intro hk; obtain ⟨hw₀, hl₀⟩ := hn hk; omega
  have empty : fits [] 0 := small rfl (Nat.zero_le _) rfl
  rw [machine_verify]
  unfold verifyOf
  rcases e.transaction with _ | t
  · exact stop _ empty
  rcases e.inclusion with _ | inc
  · exact stop _ empty
  dsimp only
  split
  · exact stop _ empty
  split
  · exact stop _ empty
  split <;> try exact stop _ empty
  rename_i cid raw n i _ _ _ _
  rcases senderBytes t with _ | s20
  · exact stop _ empty
  rcases payload e.commitment with _ | pl
  · exact stop _ empty
  dsimp only
  rw [identity_spec]
  have hi := r12_identity cid e.network.genesisHash ans
  have hw := identity_zero cid e.network.genesisHash ans
  have hp := small hw hi.1 hi.2
  generalize identityOf cid e.network.genesisHash ans = r at hi hw hp ⊢
  cases r with
  | done x qs w =>
    cases x with
    | pass =>
      dsimp only
      split
      · rename_i hk
        split
        · exact stop _ hp
        rcases optAll (e.otherAttempts.map hexBytes) with _ | others
        · exact stop _ hp
        let env := locEnv t cid s20 pl raw others n back ahead
        have hl := r12_locate env (ans.drop qs.length)
        dsimp only
        generalize locateRun env (ans.drop qs.length) = z at hl ⊢
        have bound : fits (qs ++ z.questions) (w + z.work) := by
          obtain ⟨hw', hl', _, m, hm, hb, _⟩ := hl
          change w = 0 at hw
          change qs.length ≤ 2 ∧ fullHeights qs = [] at hi
          change z.questions.length ≤ 38 + back + ahead at hl'
          refine ⟨by omega, ?_, fun h => (h hk).elim, max 1 (n - back), m, ?_, hb⟩
          · rw [List.length_append]; omega
          · rw [r12_full_append, hi.2, List.nil_append]; exact hm
        cases z with
        | done y qs' w' =>
          cases y with
          | found => exact fresh _ _ _ _ _ _ bound
          | verdict => exact stop _ bound
        | _ => exact stop _ bound
      · exact fresh _ _ _ _ _ _ hp
    | _ => exact stop _ hp
  | _ => exact stop _ hp

/-- **R12.a.** When `verifyRun` ends in `.done`, the returned logical counter `w` is at
most 36 and, except for early evidence, at most 1. X43 specifies the increment returned by the
check or decode helper -/
theorem R12a {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {r : Report} {qs : List Question} {w : Nat}
    (h : verifyRun e doc st back ahead now ans = .done r qs w) :
    w ≤ 36 ∧ (e.kind ≠ .evidenceBeforeFinality → w ≤ 1) := by
  have hb := (r12_verify e doc st back ahead now ans).1
  rw [h] at hb
  exact hb

/-- **R12.b** (locate). The full blocks asked are the heights `lo, lo+1, ...` in order, from
`lo = max 1 (stated - back)`, each once, at most `back + ahead + 1` of them, and none above the
finalized head that locate read or above `stated + ahead`. -/
theorem R12b {env : LocateEnv} {ans : List Answer} :
    ∃ m, fullHeights (locateRun env ans).questions = List.range' (max 1 (env.statedNumber - env.back)) m ∧
      m ≤ env.back + env.ahead + 1 ∧
      (0 < m → ∃ (j : Nat) (d : JsonDoc) (hb : Block), (locateRun env ans).questions[j]? = some (.block .finalized false) ∧
        ans[j]? = some (.result d) ∧ readBlock d = .ok hb ∧
        max 1 (env.statedNumber - env.back) + m ≤ min hb.number (env.statedNumber + env.ahead) + 1) := by
  obtain ⟨_, _, _, m, hm, hb, head⟩ := r12_locate env ans
  refine ⟨m, hm, hb, fun h => ?_⟩
  obtain ⟨j, d, b, hq, ha, hr, hn, _⟩ := head h
  exact ⟨j, d, b, hq, ha, hr, hn⟩

/-- **R12.b** (verify). The full blocks a run asks are consecutive ascending heights, at most
`back + ahead + 1` of them (at most 14,401 with the command's limits, X17). -/
theorem R12b_verify {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} :
    ∃ lo m, fullHeights (verifyRun e doc st back ahead now ans).questions = List.range' lo m ∧
      m ≤ back + ahead + 1 := by
  exact (r12_verify e doc st back ahead now ans).2.1

/-- **R12.c** (questions). At most `2 + 17*2 + 2 + (back + ahead + 1) + 1 + 6 = 46 + back + ahead`
questions per run (118 with the defaults, 14,446 at most), and at most 8 except for early
evidence. -/
theorem R12c {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} :
    (verifyRun e doc st back ahead now ans).questions.length ≤ 46 + back + ahead ∧
    (e.kind ≠ .evidenceBeforeFinality → (verifyRun e doc st back ahead now ans).questions.length ≤ 8) := by
  exact (r12_verify e doc st back ahead now ans).2.2

/-- **R12.c** (candidates). Before its nonce question, locate asks at most 17 receipts: the
file's transaction and at most 16 more candidates. -/
theorem R12c_candidates {env : LocateEnv} {ans : List Answer} :
    (((locateRun env ans).questions.takeWhile (fun q => !isNonce q)).filter isReceipt).length ≤ 17 := by
  exact (r12_locate env ans).2.2.1

private theorem x13_precheck {e : Evidence} {st : Option (List StatedTime)}
    (hm : Matches e) (hst : st ≠ some []) :
    matchesB e = true ∧ st.any List.isEmpty = false := by
  constructor
  · unfold Matches at hm
    simp [matchesB, hm]
  · rcases st with _ | (_ | ⟨_, _⟩) <;> first | rfl | contradiction

private theorem x13_payload {e : Evidence} (hm : Matches e) :
    ∃ pl, payload e.commitment = .ok pl := by
  have len (m : List UInt8) : (sha256 m).length = 32 := by
    simp only [sha256, Sha256.stateBytes, List.length_append, Sha256.wordBytes,
      List.length_cons, List.length_nil]
  unfold Matches commitment at hm
  split at hm <;> try contradiction
  injection hm with he
  rw [← he, payload, ite_eq_left (len _)]
  exact ⟨_, rfl⟩

private theorem x13_attempts (os : List (List UInt8)) :
    (optAll (os.map hexBytes)).isSome = true ↔ ∀ o ∈ os, (hexBytes o).isSome = true := by
  induction os with
  | nil => simp [optAll]
  | cons o os ih =>
    cases h : hexBytes o <;> simp [h, optAll, ih]

/-- **R12.c** (other attempts are all read) -/
theorem R12c_attempts {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {t : SignedTx} {inc : Inclusion}
    {cid n i : Nat} {raw s20 : List UInt8} {qs₀ : List Question} {w₀ : Nat}
    (hk : e.kind = .evidenceBeforeFinality) (hp : Prepared e st t inc cid raw n i)
    (hs : senderBytes t = some s20)
    (hid : identityRun cid e.network.genesisHash ans = .done .pass qs₀ w₀)
    (hgate : Keccak.keccak256 raw = t.hash)
    (hodd : ∃ o ∈ e.otherAttempts, hexBytes o = none) :
    verifyRun e doc st back ahead now ans = .refused .attemptRaw qs₀ 0 := by
  obtain ⟨ht, hi, hm, hst, hc, hr, hn, hj⟩ := hp
  obtain ⟨hm', hst'⟩ := x13_precheck hm hst
  obtain ⟨pl, hpl⟩ := x13_payload hm
  have ho : optAll (e.otherAttempts.map hexBytes) = none := by
    obtain ⟨o, hmem, hbad⟩ := hodd
    cases he : optAll (e.otherAttempts.map hexBytes) with
    | none => rfl
    | some os =>
      have h := (x13_attempts _).mp (by rw [he]; rfl) o hmem
      rw [hbad] at h
      contradiction
  have hz := identity_zero cid e.network.genesisHash ans
  rw [← identity_spec, hid] at hz
  change w₀ = 0 at hz
  simp [machine_verify, verifyOf, ht, hi, hm', hst', hc, hr, hn, hj, hs, hpl, hid,
    hk, hgate, ho, hz]

/-- **R12.d.** No result that `httpAnswer` gives is longer than `answerCap` bytes, and its slice
lies inside it -/
theorem R12d {r : HttpReply} {d : JsonDoc} (h : httpAnswer r = .result d) :
    d.text.size ≤ answerCap ∧ d.start ≤ d.stop ∧ d.stop ≤ d.text.size := by
  obtain ⟨_, b, doc, _, _, hcap, hscan, _, he⟩ := (httpAnswer_some (by simp)).1 h
  obtain ⟨ht, _, _, v, _, hv⟩ := scanJson_slice hscan
  obtain ⟨hd, x, hx, _⟩ := (payload_spec hv).2.2 d he
  refine ⟨by rw [hd, ht]; exact hcap, ?_⟩
  obtain ⟨kvs, rfl⟩ := field_obj hx
  have hf : doc.field Rpc.resultKey = some d := by
    unfold Rpc.payloadAnswer at he
    cases hr : doc.field Rpc.resultKey <;> rw [hr] at he
    all_goals simp only at he
    all_goals repeat' split at he
    all_goals cases he <;> rfl
  -- Exact member length and a nonempty value rule out truncation by List.take.
  have hm := member_field hv Rpc.resultKey
  rw [codes_result] at hx
  rw [hf, hx] at hm
  cases hm with
  | some info =>
    obtain ⟨⟨_, hv'⟩, hlen⟩ := info
    obtain ⟨_, _, hfirst, _⟩ := reader_start hv'
    have hpos : 0 < (slice d).length := by rw [hfirst]; simp
    simp only [slice, reader_list, List.length_take, List.length_drop, Array.length_toList,
      ByteArray.size_data] at hlen hpos
    omega

private theorem x13_candidates {env : LocateEnv} {n w k : Nat} {os : List (List UInt8)}
    {cs ds : List Cand} (hc : candidates env n os w cs = .ok (k, ds)) (P : Cand → Prop)
    (good : ∀ c ∈ cs, P c)
    (add : ∀ o ∈ os, ∀ t, Transaction.check o env.chainId env.sender20 (some env.expected) = .ok t →
      t.intent.nonce = n → P ⟨o, t.hash⟩) :
    ∀ c ∈ ds, P c := by
  induction os generalizing w cs with
  | nil => cases hc; exact good
  | cons o os ih =>
    rw [candidates] at hc
    split at hc
    · cases hc; exact good
    rw [recover] at hc
    have tail := fun x (hx : x ∈ os) => add x (List.mem_cons_of_mem o hx)
    cases ht : Transaction.check o env.chainId env.sender20 (some env.expected) with
    | error err =>
      rw [ht] at hc
      cases err with
      | noReason => contradiction
      | reason => exact ih hc good tail
    | ok t =>
      simp only [ht] at hc
      split at hc
      · rename_i hn
        refine ih hc ?_ tail
        rw [List.forall_mem_append, List.forall_mem_singleton, (r12_check ht).1]
        exact ⟨good, add o (by simp) t ht hn.1⟩
      · exact ih hc good tail

private theorem x13_scan {s : LocateState} {xs : List JsonDoc} {i w j k : Nat} {c : Cand}
    (h : scanListed s xs i w = .ask c j k) :
    ∃ p d ls, j = i + p ∧ xs[p]? = some d ∧ readListed d = some ls ∧ ls.signed = .bytes c.raw := by
  induction xs generalizing i with
  | nil => contradiction
  | cons d ds ih =>
    rw [scanListed] at h
    split at h <;> try contradiction
    rename_i ls hl
    split at h
    · obtain ⟨p, d', ls', hj, hp, hr, hs⟩ := ih h
      exact ⟨p + 1, d', ls', by omega, hp, hr, hs⟩
    simp only [recover] at h
    repeat' split at h
    all_goals cases h
    rename_i ht
    have ht' := Recovered.checked.inj (Prod.mk.inj ht).2
    refine ⟨0, d, ls, rfl, rfl, hl, ?_⟩
    dsimp only
    rw [(r12_check ht').1]
    assumption

private theorem x13_drive {σ α : Type} {step : σ → Answer → Move σ α} {work : σ → Nat}
    {m : Move σ α} {ans : List Answer} {x : α} {qs : List Question} {w : Nat}
    (h : drive step work m ans [] = .done x qs w)
    (P : Move σ α → Prop) (start : P m)
    (keep : ∀ q s a (k : Nat), P (.ask q s) → qs[k]? = some q → ans[k]? = some a → P (step s a)) :
    ∃ s, P (.done x s) := by
  -- At each step the reversed accumulator and the unused answers share one position.
  suffices ∀ (as : List Answer) (pre : List Question) (u : Move σ α),
      ans.drop pre.length = as → P u →
      drive step work u as pre.reverse = .done x qs w → ∃ s, P (.done x s) from
    this ans [] m rfl start h
  intro as
  induction as with
  | nil =>
    intro pre u _ hu hd
    cases u <;> cases hd
    exact ⟨_, hu⟩
  | cons a as ih =>
    intro pre u ha hu hd
    cases u with
    | done => cases hd; exact ⟨_, hu⟩
    | refused => contradiction
    | ask q s =>
      have hq := r9_next step work s q (a :: as) pre
      rw [hd, SubRun.questions] at hq
      have he : ans[pre.length]? = some a := by
        rw [← Nat.add_zero pre.length, ← List.getElem?_drop, ha]; rfl
      refine ih (pre ++ [q]) (step s a) ?_ (keep q s a _ hu hq he) ?_
      · simpa using congrArg (List.drop 1) ha
      · simpa [drive] using hd

/-- **X1.** locate never selects another transaction: what it returns is the file's own signed
bytes, one of the first 32 other attempts, or the signed bytes rebuilt from a transaction listed
in a full block it asked for (at the height it returns, with the hash and the index it returns).
A2 checks the returned number before the command passes on the answer. By R10 it has the file's
sender, the first check's nonce and the payload -/
theorem X1 {env : LocateEnv} {ans : List Answer} {l : Located} {qs : List Question} {w : Nat}
    (h : locateRun env ans = .done (.found l) qs w) :
    l.raw = env.raw ∨ l.raw ∈ env.others.take (2 * siblings) ∨
    ∃ (k : Nat) (d : JsonDoc) (b : FullBlock) (ld : JsonDoc) (ls : Listed),
      qs[k]? = some (.block (.num l.number) true) ∧ ans[k]? = some (.result d) ∧
      readFullBlock d = .ok b ∧ l.blockHash = b.hash ∧ b.transactions[l.index]? = some ld ∧
      readListed ld = some ls ∧ ls.signed = .bytes l.raw := by
  let file (c : Cand) := c.raw = env.raw ∨ c.raw ∈ env.others.take (2 * siblings)
  let source (raw : List UInt8) (n : Nat) (bh : List UInt8) (i : Nat) :=
    raw = env.raw ∨ raw ∈ env.others.take (2 * siblings) ∨
    ∃ (k : Nat) (d : JsonDoc) (b : FullBlock) (ld : JsonDoc) (ls : Listed),
      qs[k]? = some (.block (.num n) true) ∧ ans[k]? = some (.result d) ∧
      readFullBlock d = .ok b ∧ bh = b.hash ∧ b.transactions[i]? = some ld ∧
      readListed ld = some ls ∧ ls.signed = .bytes raw
  -- Receipt lookup keeps the file origin. A full block supplies the origin for the last receipt.
  let ok : Move LocateState LocateEnd → Prop
    | .ask q s =>
      match s.stage with
      | .byReceipt c rest | .byBlock c rest _ => file c ∧ ∀ d ∈ rest, file d
      | .search n _ => q = .block (.num n) true
      | .found c n bh i _ => source c.raw n bh i
      | _ => True
    | .done (.found x) _ => source x.raw x.number x.blockHash x.index
    | _ => True
  have next (s : LocateState) (cs : List Cand) (hc : ∀ c ∈ cs, file c) :
      ok (nextCandidate s cs) := by
    cases cs <;> simp [nextCandidate, ok] at hc ⊢
    exact hc
  have start : ok (locateStart env) := by
    simp only [locateStart, recover]
    cases hf : Transaction.check env.raw env.chainId env.sender20 (some env.expected) with
    | error err => cases err <;> trivial
    | ok first =>
      dsimp only
      split
      · trivial
      rename_i k cs hc
      apply next
      apply x13_candidates hc file
      · simp [file, (r12_check hf).1]
      · exact fun o ho _ _ _ => .inr ho
  have keep (q : Question) (s : LocateState) (a : Answer) (k : Nat) (hp : ok (.ask q s))
      (hq : qs[k]? = some q) (ha : ans[k]? = some a) : ok (locateStep s a) := by
    cases a with
    | result d =>
      simp only [locateStep]
      dsimp only [ok] at hp
      cases hs : s.stage <;> rw [hs] at hp <;> dsimp only at hp ⊢
      case search n hi =>
        subst q
        split
        · trivial
        · trivial
        rename_i b hb
        cases hz : scanListed s b.transactions 0 s.work with
        | ask c i u =>
          obtain ⟨p, ld, ls, hi, hd, hl, hr⟩ := x13_scan hz
          rw [Nat.zero_add] at hi
          subst i
          exact .inr (.inr ⟨k, d, b, ld, ls, hq, ha, hb, rfl, hd, hl, hr⟩)
        | next => dsimp only; split; rfl; trivial
        | _ => trivial
      all_goals
        repeat' first | split | dsimp only
        all_goals first
          | exact next s _ hp.2
          | exact hp
          | exact hp.1.elim Or.inl (fun hm => .inr (.inl hm))
          | rfl
          | trivial
    | _ => trivial
  obtain ⟨_, hf⟩ := x13_drive h ok start keep
  exact hf

/-- **X2** is restated as R9.b with its sub-machine forms : only an actual
shape-check failure is guaranteed `unavailable`; unknown fields are ignored, and a well-formed
answer can lead to a decision (a receipt status `0x2` to `invalid`). No separate statement. -/
example : True := trivial

private theorem x13_valid_time {e : Evidence} {inc : Inclusion} {st : Option (List StatedTime)}
    {blk : Block} {fs : Facts} {c : ChainReport} (hk : e.kind = .evidence)
    (hi : e.inclusion = some inc) (hc : validReport e inc st blk fs = some c)
    (hv : c.status = .valid) :
    ∃ i ts, e.inclusion = some i ∧ c.recordedTime = some ts ∧ i.blockTime = .aware ts := by
  refine ⟨inc, blk.timestamp * 1000000, hi, ?_⟩
  simp only [validReport, hk, true_and] at hc
  split at hc
  · cases hc; contradiction
  rename_i ha
  have he : inc.blockTime = .aware (blk.timestamp * 1000000 : Nat) := by
    cases ht : inc.blockTime <;> simp [isAwareAt, ht] at ha ⊢
    exact ha
  refine ⟨?_, he⟩
  repeat' split at hc
  all_goals cases hc
  all_goals first | contradiction | rfl

/-- **X3** (valid final evidence states its block's time). When final evidence is `valid`, its
`inclusion.blockTime` is an instant equal to the recorded time. -/
theorem X3_valid {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {r : Report} {qs : List Question} {w : Nat}
    (h : verifyRun e doc st back ahead now ans = .done r qs w) (hk : e.kind = .evidence)
    (hv : r.chain.status = .valid) :
    ∃ inc ts, e.inclusion = some inc ∧ r.chain.recordedTime = some ts ∧ inc.blockTime = .aware ts := by
  rw [machine_verify] at h
  simp only [verifyOf, hk, reduceCtorEq, ↓reduceIte, freshStage] at h
  repeat' split at h
  all_goals cases h
  all_goals try contradiction
  · exact (r9_verdict _ _ _ _ hv).elim
  · rename_i hc
    exact x13_valid_time hk (by assumption) hc hv

/-- **X3** (an edited time). Final evidence: verify's identity check passed, then fresh_check,
held to the file's own block, number, index and transaction hash, passed
with the block `blk`, and the file states another time than `blk`'s (a time without offset is
never equal): the chain result is `invalid`, reason `block_time`; the printed outcome is
`mismatch` exactly when a document was given and its digest differs, else `invalid`. -/
theorem X3_edited {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {r : Report} {qs : List Question}
    {w w₀ w₁ cid n i : Nat} {t : SignedTx} {inc : Inclusion} {raw s20 pl : List UInt8} {blk : Block}
    {qs₀ qs₁ : List Question}
    (h : verifyRun e doc st back ahead now ans = .done r qs w) (hk : e.kind = .evidence)
    (hp : Prepared e st t inc cid raw n i) (hs : senderBytes t = some s20) (hpl : payload e.commitment = .ok pl)
    (hid : identityRun cid e.network.genesisHash ans = .done .pass qs₀ w₀)
    (hf : freshCheckRun (freshEnvOf e cid s20 pl raw t.hash n inc.blockHash i) (ans.drop qs₀.length) =
      .done (.valid blk) qs₁ w₁)
    (hne : isAwareAt inc.blockTime (blk.timestamp * 1000000 : Nat) = false) :
    r.chain.status = .invalid ∧ r.chain.reason = some .blockTime ∧ qs = qs₀ ++ qs₁ ∧
    (outcome r.toResult = .mismatch ↔ ∃ d, doc = some d ∧ d.digest ≠ e.documentSha256) ∧
    (outcome r.toResult = .invalid ∨ outcome r.toResult = .mismatch) := by
  obtain ⟨ht, hi, hm, hst, hc, hr, hn, hj⟩ := hp
  obtain ⟨hm', hst'⟩ := x13_precheck hm hst
  simp only [machine_verify, verifyOf, ht, hi, hm', hst', Bool.true_eq_false,
    Bool.false_eq_true, ↓reduceIte, hc, hr, hn, hj, hs, hpl, hid, hk, reduceCtorEq,
    freshStage, hf, validReport, hne, and_self] at h
  cases h
  refine ⟨rfl, rfl, rfl, ?_, r9_invalid_outcome rfl⟩
  cases doc <;> simp [outcome, Report.toResult, reportOf, withFacts, documentDiffers]

/-- **X4.** `evidenceReady` holds exactly when the kind is `evidence`, or when it is early
evidence and the chain result is `valid`. -/
theorem X4 {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {r : Report} {qs : List Question} {w : Nat}
    (h : verifyRun e doc st back ahead now ans = .done r qs w) :
    r.evidenceReady = true ↔
      (e.kind = .evidence ∨ (e.kind = .evidenceBeforeFinality ∧ r.chain.status = .valid)) := by
  rw [machine_verify] at h
  simp only [verifyOf, freshStage] at h
  repeat' split at h
  all_goals cases h
  all_goals simp [reportOf]

private theorem x13_local_reason (k : PackageKind) (rs : TxReason) (fs : Facts) :
    let c := verdictReport k none ⟨.invalid, localReason rs⟩ fs
    c.status = .invalid ∧ c.reason = some (localReason rs) := by
  cases rs <;> exact ⟨rfl, rfl⟩

/-- **X5.** When verify reaches the chain check (`Prepared`), the identity answers pass, for
early evidence the stated hash is the Keccak-256 of the signed bytes and every other attempt
decodes, and the file's own transaction fails the local check with a reason: the run asks only the
identity questions, and the result is `invalid` with that reason's code (`signature`, `network`,
`payload` or `intent`: checks.py:16-17) -/
theorem X5 {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {t : SignedTx} {inc : Inclusion}
    {cid n i : Nat} {raw s20 pl : List UInt8} {qs₀ : List Question} {w₀ : Nat} {rs : TxReason}
    (hp : Prepared e st t inc cid raw n i) (hs : senderBytes t = some s20)
    (hpl : payload e.commitment = .ok pl)
    (hid : identityRun cid e.network.genesisHash ans = .done .pass qs₀ w₀)
    (hgate : e.kind = .evidenceBeforeFinality → Keccak.keccak256 raw = t.hash)
    (hothers : e.kind = .evidenceBeforeFinality → ∀ o ∈ e.otherAttempts, (hexBytes o).isSome = true)
    (hchk : Transaction.check raw cid s20 (some pl) = .error (.reason rs)) :
    ∃ r w, verifyRun e doc st back ahead now ans = .done r qs₀ w ∧
      r.chain.status = .invalid ∧ r.chain.reason = some (localReason rs) := by
  obtain ⟨ht, hi, hm, hst, hc, hr, hn, hj⟩ := hp
  obtain ⟨hm', hst'⟩ := x13_precheck hm hst
  simp only [machine_verify, verifyOf, ht, hi, hm', hst', Bool.true_eq_false,
    Bool.false_eq_true, ↓reduceIte, hc, hr, hn, hj, hs, hpl, hid]
  by_cases hk : e.kind = .evidenceBeforeFinality
  · obtain ⟨others, ho⟩ := Option.isSome_iff_exists.mp ((x13_attempts _).mpr (hothers hk))
    simp only [hk, ↓reduceIte, hgate hk, ne_eq, not_true_eq_false, ho, locateRun,
      locateStart, recover, locEnv, hchk, drive, List.reverse_nil, List.append_nil]
    exact ⟨_, _, rfl, x13_local_reason _ _ _⟩
  · simp only [hk, ↓reduceIte, freshStage, fresh_spec, freshOf, freshEnvOf, hchk,
      List.append_nil]
    exact ⟨_, _, rfl, x13_local_reason _ _ _⟩

private theorem x13_receipt (s : LocateState) (cs : List Cand) (ans : List Answer)
    (P : List UInt8 → Prop) (good : ∀ c ∈ cs, P c.hash) {hh : List UInt8}
    (h : Question.receipt hh ∈ (drive locateStep LocateState.work (nextCandidate s cs) ans []
      |>.questions.takeWhile (fun q => !isNonce q))) : P hh := by
  induction cs generalizing s ans with
  | nil =>
    cases ans with
    | nil => simp [nextCandidate, drive, SubRun.questions, isNonce] at h
    | cons => simp [nextCandidate, r12_ask, r12_after, isNonce] at h
  | cons c cs ih =>
    simp only [List.forall_mem_cons] at good
    cases ans with
    | nil =>
      simp [nextCandidate, drive, SubRun.questions, isNonce] at h
      exact h.symm ▸ good.1
    | cons a as =>
      simp only [nextCandidate, r12_ask, r12_after, List.takeWhile_cons, isNonce, Bool.not_false,
        ↓reduceIte, List.mem_cons, Question.receipt.injEq] at h
      rcases h with rfl | h
      · exact good.1
      cases a with
      | result d =>
        simp only [locateStep] at h
        split at h
        · simp [unavailableBy, drive, SubRun.questions] at h
        · exact ih _ _ good.2 h
        · cases as with
          | nil => simp [drive, SubRun.questions] at h
          | cons b bs =>
            simp only [r12_ask, r12_after, List.takeWhile_cons, Bool.not_false,
              ↓reduceIte, List.mem_cons, reduceCtorEq, false_or] at h
            cases b <;> simp only [locateStep] at h
            all_goals repeat' split at h
            all_goals first | exact ih _ _ good.2 h | simp [unavailableBy, drive, SubRun.questions] at h
      | _ => simp [locateStep, unavailableBy, drive, SubRun.questions] at h

/-- **X6.** An other attempt that fails the local check never causes a question: every receipt
locate asks before its nonce question is for the file's transaction or for an other attempt among
the first 32 that passes the check with the same nonce. -/
theorem X6 {env : LocateEnv} {ans : List Answer} {first : Transaction.Checked} {k : Nat}
    {hh : List UInt8}
    (hfirst : Transaction.check env.raw env.chainId env.sender20 (some env.expected) = .ok first)
    (hk : k < ((locateRun env ans).questions.takeWhile (fun q => !isNonce q)).length)
    (hq : (locateRun env ans).questions[k]? = some (.receipt hh)) :
    hh = first.hash ∨
      ∃ o ∈ env.others.take (2 * siblings), ∃ t,
        Transaction.check o env.chainId env.sender20 (some env.expected) = .ok t ∧ t.hash = hh ∧
        t.intent.nonce = first.intent.nonce := by
  let P (h : List UInt8) := h = first.hash ∨
    ∃ o ∈ env.others.take (2 * siblings), ∃ t,
      Transaction.check o env.chainId env.sender20 (some env.expected) = .ok t ∧ t.hash = h ∧
      t.intent.nonce = first.intent.nonce
  obtain ⟨tail, he⟩ := List.takeWhile_prefix (l := (locateRun env ans).questions)
    (fun q => !isNonce q)
  rw [← he, List.getElem?_append_left hk] at hq
  have hm := List.mem_of_getElem? hq
  simp only [locateRun, locateStart, recover, hfirst] at hm
  split at hm
  · simp [drive, SubRun.questions] at hm
  rename_i u cs hc
  refine x13_receipt _ _ _ P ?_ hm
  apply x13_candidates hc (fun c => P c.hash)
  · simp [P]
  · exact fun o ho t ht hn => .inr ⟨o, ho, t, ht, rfl, hn⟩

namespace BProof

private theorem hexLoop_eq (acc bs : List UInt8) : Render.hexLoop acc bs = acc.reverse ++ hexEncode bs := by
  induction bs generalizing acc with
  | nil => simp [Render.hexLoop, hexEncode]
  | cons b bs ih => simp [Render.hexLoop, hexEncode, ih]

private theorem hexOf_eq (bs : List UInt8) : Render.hexOf bs = hexEncode bs := by
  simp [Render.hexOf, hexLoop_eq]

private theorem digit_eq : ∀ d, d < 10 → (Nat.digitChar d).toNat.toUInt8 = UInt8.ofNat (0x30 + d) := by decide

private theorem decLoop_eq (fuel n : Nat) (ds : List Char) :
    Time.decLoop fuel n (ds.map (fun c => c.toNat.toUInt8)) =
      (Nat.toDigitsCore 10 fuel n ds).map (fun c => c.toNat.toUInt8) := by
  induction fuel generalizing n ds with
  | zero => simp [Time.decLoop, Nat.toDigitsCore]
  | succ f ih =>
    have hd := digit_eq (n % 10) (Nat.mod_lt _ (by decide))
    simp only [Time.decLoop, Nat.toDigitsCore]
    split
    · simp [hd]
    · have := ih (n / 10) (Nat.digitChar (n % 10) :: ds)
      simp only [List.map_cons] at this
      rw [hd] at this
      exact this

private theorem decText_eq (n : Nat) : Time.decText n = Spec.decText n := by
  have := decLoop_eq (n + 1) n []
  simpa [Time.decText, Spec.decText, Nat.toDigits] using this

private theorem padDec_eq (k v : Nat) : Time.padDec k v = Spec.padDec k v := by
  simp [Time.padDec, Spec.padDec, decText_eq]

private theorem civil_eq : Time.civilFromDays = Spec.civilFromDays := by
  funext d; rfl

private theorem jsonTime_eq (t : Nat) : Time.jsonTime t = Spec.timeText t := by
  simp only [Time.jsonTime, Time.stamp, Spec.timeText, padDec_eq, civil_eq]

private theorem member_eq : Render.member = Spec.member := by funext n k v; rfl
private theorem jstr_eq : Render.jstr = Spec.jstr := by funext b; rfl
private theorem boolText_eq : Render.boolText = Spec.boolText := by funext b; cases b <;> rfl
private theorem jopt_eq {α : Type} (f : α → List UInt8) (o : Option α) : Render.jopt f o = Spec.jopt f o := by
  cases o <;> rfl

private theorem resultJson_eq (o : Outcome) (r : Report) : resultJson o r = Spec.resultText o r := by
  have hdoc : Render.docText r.document = (match r.document with
      | none => Spec.bytesOf "null"
      | some d => Spec.bytesOf "{\n" ++ Spec.joinLines [Spec.member 3 (Spec.bytesOf "inputKind") (Spec.jstr d.inputKind.name),
          Spec.member 3 (Spec.bytesOf "digestMatches") (Spec.boolText d.digestMatches)] ++ Spec.bytesOf "\n  }") := by
    cases r.document <;> rfl
  have hts : Render.timeStr = fun t => Spec.jstr (Spec.timeText t) := by
    funext t; simp [Render.timeStr, jsonTime_eq, jstr_eq]
  have hds : Render.decStr = fun n => Spec.jstr (Spec.decText n) := by
    funext n; simp [Render.decStr, decText_eq, jstr_eq]
  have hhx : Render.hex0x = fun h => Spec.jstr (Spec.bytesOf "0x" ++ hexEncode h) := by
    funext h; simp only [Render.hex0x, hexOf_eq, jstr_eq]; rfl
  simp only [resultJson, Spec.resultText, Render.chainText, hdoc, hts, hds, hhx, member_eq, jstr_eq, boolText_eq, jopt_eq,
    Spec.joinLines, List.append_assoc]
  rfl

private theorem note_eq (e : Evidence) (r : Report) : Render.note e r = Spec.note e r := by
  simp only [Render.note, Spec.note, hexOf_eq, decText_eq]
  rfl

/-- Every byte below 128. -/
def Asc (l : List UInt8) : Prop := ∀ b ∈ l, b < 128

private theorem asc_nil : Asc [] := by intro b hb; cases hb

private theorem asc_append_iff {a b : List UInt8} : Asc (a ++ b) ↔ Asc a ∧ Asc b := by
  simp only [Asc, List.mem_append]
  constructor
  · intro h; exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · intro h x hx; cases hx with
    | inl hx => exact h.1 x hx
    | inr hx => exact h.2 x hx

private theorem asc_cons_iff {x : UInt8} {l : List UInt8} : Asc (x :: l) ↔ x < 128 ∧ Asc l := by
  simp only [Asc, List.mem_cons]
  constructor
  · intro h; exact ⟨h x (Or.inl rfl), fun y hy => h y (Or.inr hy)⟩
  · intro h y hy; cases hy with
    | inl hy => rw [hy]; exact h.1
    | inr hy => exact h.2 y hy

private theorem asc_all {l : List UInt8} (h : l.all (fun b => decide (b < 128)) = true) : Asc l := by
  intro b hb
  have := List.all_eq_true.mp h b hb
  simpa using this

private theorem asc_replicate (n : Nat) (x : UInt8) (hx : x < 128) : Asc (List.replicate n x) := by
  intro b hb
  rw [List.eq_of_mem_replicate hb]; exact hx

private theorem hexDigit_lt (x : UInt8) (hx : x.toNat < 16) : hexDigit x < 128 := by
  unfold hexDigit
  split
  · rename_i h
    rw [UInt8.lt_iff_toNat_lt] at h ⊢
    rw [UInt8.toNat_add]
    simp at h ⊢
    omega
  · rw [UInt8.lt_iff_toNat_lt]
    rw [UInt8.toNat_add]
    simp
    omega

private theorem asc_hexEncode (bs : List UInt8) : Asc (hexEncode bs) := by
  induction bs with
  | nil => exact asc_nil
  | cons b bs ih =>
    simp only [hexEncode, asc_cons_iff]
    refine ⟨hexDigit_lt _ ?_, hexDigit_lt _ ?_, ih⟩
    · rw [UInt8.toNat_div]; have := b.toNat_lt; simp; omega
    · rw [UInt8.toNat_mod]; simp; omega

private theorem asc_hexOf (bs : List UInt8) : Asc (Render.hexOf bs) := by
  have h : ∀ acc bs, Render.hexLoop acc bs = acc.reverse ++ hexEncode bs := by
    intro acc bs
    induction bs generalizing acc with
    | nil => simp [Render.hexLoop, hexEncode]
    | cons b bs ih => simp [Render.hexLoop, hexEncode, ih]
  simp only [Render.hexOf, h, List.reverse_nil, List.nil_append]
  exact asc_hexEncode bs

private theorem asc_decLoop (fuel n : Nat) (acc : List UInt8) (h : Asc acc) : Asc (Time.decLoop fuel n acc) := by
  induction fuel generalizing n acc with
  | zero => simpa [Time.decLoop] using h
  | succ f ih =>
    have hd : UInt8.ofNat (0x30 + n % 10) < 128 := by
      rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat]; simp; omega
    simp only [Time.decLoop]
    split
    · exact asc_cons_iff.mpr ⟨hd, h⟩
    · exact ih _ _ (asc_cons_iff.mpr ⟨hd, h⟩)

private theorem asc_decText (n : Nat) : Asc (Time.decText n) := asc_decLoop _ _ _ asc_nil

private theorem asc_padDec (k v : Nat) : Asc (Time.padDec k v) := by
  simp only [Time.padDec]
  exact asc_append_iff.mpr ⟨asc_replicate _ _ (by decide), asc_decText v⟩

private theorem asc_app {a b : List UInt8} (ha : Asc a) (hb : Asc b) : Asc (a ++ b) := asc_append_iff.mpr ⟨ha, hb⟩

private theorem asc_stamp (t : Nat) (ending : List UInt8) (he : Asc ending) : Asc (Time.stamp t ending) := by
  unfold Time.stamp
  have hf : Asc (if t % 1000000 = 0 then [] else [46] ++ Time.padDec 6 (t % 1000000)) := by
    split
    · exact asc_nil
    · exact asc_app (asc_all rfl) (asc_padDec _ _)
  simp only [asc_append_iff, and_assoc]
  exact ⟨asc_padDec _ _, asc_all rfl, asc_padDec _ _, asc_all rfl, asc_padDec _ _, asc_all rfl, asc_padDec _ _,
    asc_all rfl, asc_padDec _ _, asc_all rfl, asc_padDec _ _, hf, he⟩

private theorem asc_jsonTime (t : Nat) : Asc (Time.jsonTime t) := asc_stamp t _ (asc_cons_iff.mpr ⟨by decide, asc_nil⟩)

private theorem asc_outcome (o : Outcome) : Asc o.name := by cases o <;> exact asc_all rfl
private theorem asc_status (s : ChainStatus) : Asc s.name := by cases s <;> exact asc_all rfl
private theorem asc_finality (s : Finality) : Asc s.name := by cases s <;> exact asc_all rfl
private theorem asc_reason (s : ChainReason) : Asc s.name := by cases s <;> exact asc_all rfl
private theorem asc_input (s : InputKind) : Asc s.name := by cases s <;> exact asc_all rfl

private theorem asc_jstr {b : List UInt8} (h : Asc b) : Asc (Render.jstr b) := by
  simp only [Render.jstr, asc_append_iff, asc_cons_iff, asc_nil, h]; decide

private theorem asc_member (n : Nat) {k v : List UInt8} (hk : Asc k) (hv : Asc v) : Asc (Render.member n k v) := by
  simp only [Render.member, asc_append_iff]
  exact ⟨⟨⟨asc_replicate _ _ (by decide), asc_jstr hk⟩, asc_all rfl⟩, hv⟩

private theorem asc_jopt {α : Type} (f : α → List UInt8) (o : Option α) (hf : ∀ x, Asc (f x)) : Asc (Render.jopt f o) := by
  cases o with
  | none => exact asc_all rfl
  | some x => exact hf x

private theorem asc_boolText (b : Bool) : Asc (Render.boolText b) := by cases b <;> exact asc_all rfl

private theorem asc_timeStr (t : Nat) : Asc (Render.timeStr t) := asc_jstr (asc_jsonTime t)
private theorem asc_decStr (n : Nat) : Asc (Render.decStr n) := asc_jstr (asc_decText n)
private theorem asc_hex0x (h : List UInt8) : Asc (Render.hex0x h) := asc_jstr (asc_app (asc_all rfl) (asc_hexOf h))
private theorem asc_sep : Asc Render.sep := asc_all rfl

private theorem asc_doc (x : Option DocumentResult) : Asc (Render.docText x) := by
  cases x with
  | none => exact asc_all rfl
  | some d =>
    simp only [Render.docText, asc_append_iff, and_assoc]
    refine ⟨asc_all rfl, ?_, asc_sep, ?_, asc_all rfl⟩
    · exact asc_member 3 (asc_all rfl) (asc_jstr (asc_input _))
    · exact asc_member 3 (asc_all rfl) (asc_boolText _)

private theorem asc_chain (c : ChainReport) : Asc (Render.chainText c) := by
  simp only [Render.chainText, asc_append_iff, and_assoc]
  refine ⟨?_, asc_sep, ?_, asc_sep, ?_, asc_sep, ?_, asc_sep, ?_, asc_sep, ?_, asc_sep, ?_, asc_sep, ?_, asc_sep, ?_,
    asc_sep, ?_⟩
  · exact asc_member 3 (asc_all rfl) (asc_jstr (asc_status _))
  · exact asc_member 3 (asc_all rfl) (asc_jstr (asc_finality _))
  · exact asc_member 3 (asc_all rfl) (asc_jopt _ _ (fun x => asc_jstr (asc_reason x)))
  · exact asc_member 3 (asc_all rfl) (asc_jopt _ _ asc_timeStr)
  · exact asc_member 3 (asc_all rfl) (asc_jopt _ _ asc_decStr)
  · exact asc_member 3 (asc_all rfl) (asc_jopt _ _ asc_hex0x)
  · exact asc_member 3 (asc_all rfl) (asc_jopt _ _ asc_decStr)
  · exact asc_member 3 (asc_all rfl) (asc_jopt _ _ asc_hex0x)
  · exact asc_member 3 (asc_all rfl) (asc_jopt _ _ asc_timeStr)
  · exact asc_member 3 (asc_all rfl) (asc_jopt _ _ asc_timeStr)

private theorem asc_resultJson (o : Outcome) (r : Report) : Asc (resultJson o r) := by
  simp only [resultJson, asc_append_iff, and_assoc]
  refine ⟨asc_all rfl, ?_, asc_sep, ?_, asc_all rfl⟩
  · exact asc_member 1 (asc_all rfl) (asc_jstr (asc_outcome o))
  · apply asc_member 1 (asc_all rfl)
    simp only [asc_append_iff, and_assoc]
    refine ⟨asc_all rfl, ?_, asc_sep, ?_, asc_sep, ?_, asc_sep, ?_, asc_all rfl⟩
    · exact asc_member 2 (asc_all rfl) (asc_doc _)
    · apply asc_member 2 (asc_all rfl)
      simp only [asc_append_iff, and_assoc]
      exact ⟨asc_all rfl, asc_member 3 (asc_all rfl) (asc_boolText _), asc_all rfl⟩
    · apply asc_member 2 (asc_all rfl)
      simp only [asc_append_iff, and_assoc]
      exact ⟨asc_all rfl, asc_chain _, asc_all rfl⟩
    · exact asc_member 2 (asc_all rfl) (asc_boolText _)

private theorem finish_range {s : Cli.Seen} {a : Args} (h : Cli.finish s = .args a) : a.back ≤ 7200 ∧ a.ahead ≤ 7200 := by
  unfold Cli.finish at h
  split at h
  · cases h
  · cases h
  · cases h
  · split at h
    · cases h
    · simp only at h
      split at h
      · rename_i hr
        cases h
        simp only
        omega
      · cases h

end BProof

/-- **X7** (a result). The exit code of a result is that of its outcome: 0, 1 or 2. (Where the
Python prints the result and then raises `KeyError`, the run does not end with a result:
`run_blockNumberKey`.) -/
theorem X7_result (e : Evidence) (r : Report) :
    (render (.result e r)).exit = exitOf (outcome r.toResult) := by
  rfl

/-- **X7** (the other endings). Not evidence: 1; an argparse error: 2; help: 0; refused: 1. -/
theorem X7_others (loc msg : List UInt8) (why : Refusal) :
    (render (.notEvidence loc)).exit = 1 ∧ (render (.usage msg)).exit = 2 ∧ (render .help).exit = 0 ∧
    (render (.refused why)).exit = 1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **X8** (a result). stdout is exactly the JSON of the outcome and the result with a newline,
and ASCII (`json.dumps` escapes the rest). -/
theorem X8_result (e : Evidence) (r : Report) :
    (render (.result e r)).stdout = resultJson (outcome r.toResult) r ++ [0x0A] ∧
    ∀ b ∈ (render (.result e r)).stdout, b < 128 := by
  refine ⟨rfl, ?_⟩
  show BProof.Asc (resultJson (outcome r.toResult) r ++ [0x0A])
  exact BProof.asc_append_iff.mpr ⟨BProof.asc_resultJson _ _, BProof.asc_all rfl⟩

/-- **X8** (the other endings). stdout is empty when the file is not evidence, for an argparse
error, and for a refused run (help prints on stdout: tested, T5). -/
theorem X8_others (loc msg : List UInt8) (why : Refusal) :
    (render (.notEvidence loc)).stdout = [] ∧ (render (.usage msg)).stdout = [] ∧
    (render (.refused why)).stdout = [] := by
  exact ⟨rfl, rfl, rfl⟩

/-- **X9.** The document never influences the questions: with the same evidence, signer history,
window, `now` and answers, two documents give the same questions, the same work, the same ending
and the same commitment, chain result and readiness -/
theorem X9 {e : Evidence} {d₁ d₂ : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} :
    (verifyRun e d₁ st back ahead now ans).map (fun r => (r.commitment, r.chain, r.evidenceReady)) =
      (verifyRun e d₂ st back ahead now ans).map (fun r => (r.commitment, r.chain, r.evidenceReady)) := by
  have fresh (inc loc env fs ps w) :
      (freshStage e inc st loc env fs ps w ans d₁).map (fun r => (r.commitment, r.chain, r.evidenceReady)) =
      (freshStage e inc st loc env fs ps w ans d₂).map (fun r => (r.commitment, r.chain, r.evidenceReady)) := by
    unfold freshStage
    repeat' first | rfl | split
  rw [machine_verify, machine_verify]
  unfold verifyOf
  repeat' first | rfl | exact fresh _ _ _ _ _ _ | split

private theorem rpc_hexBytesLoop (acc bs : List UInt8) : Rpc.hexBytesLoop acc bs = acc.reverse ++ hexEncode bs := by
  induction bs generalizing acc with
  | nil => simp [Rpc.hexBytesLoop, hexEncode]
  | cons x xs ih => simp [Rpc.hexBytesLoop, hexEncode, ih, Rpc.hexDigit, hexDigit]

private theorem rpc_hexBytes (bs : List UInt8) : Rpc.hexBytes bs = hexEncode bs := by
  simp [Rpc.hexBytes, rpc_hexBytesLoop]

private theorem rpc_hexDigitNat (n : Nat) : Rpc.hexDigitNat n = (Nat.digitChar (n % 16)).toNat.toUInt8 := by
  have h : n % 16 < 16 := Nat.mod_lt _ (by decide)
  have key : ∀ k, k < 16 → Rpc.hexDigit (UInt8.ofNat k) = (Nat.digitChar k).toNat.toUInt8 := by decide
  simp only [Rpc.hexDigitNat]
  exact key _ h

private theorem rpc_hexNatLoop (fuel n : Nat) (ds : List Char) :
    Rpc.hexNatLoop fuel n (ds.map (fun c => c.toNat.toUInt8)) =
      (Nat.toDigitsCore 16 fuel n ds).map (fun c => c.toNat.toUInt8) := by
  induction fuel generalizing n ds with
  | zero => simp [Rpc.hexNatLoop, Nat.toDigitsCore]
  | succ f ih =>
    simp only [Rpc.hexNatLoop, Nat.toDigitsCore]
    by_cases h : n / 16 = 0
    · simp [h, rpc_hexDigitNat]
    · simp only [h, ite_false]
      rw [← ih]
      simp [rpc_hexDigitNat]

private theorem rpc_hexNat (n : Nat) : Rpc.hexNat n = Spec.hexNat n := by
  have := rpc_hexNatLoop (n + 1) n []
  simpa [Rpc.hexNat, Spec.hexNat, Nat.toDigits] using this

/-- **X10.** Every request body is one of the four read questions; for a well-formed question
(`QuestionOk`: a nonce question's sender is `0x` and 40 hexadecimal digits, which needs no JSON
escape) it is byte for byte what httpx sends; `questions_ok` says verify asks only those, and that
the nonce question carries the file's sender text verbatim . No question
sends a transaction (the `Question` type has no such constructor). -/
theorem X10 (q : Question) : requestBody q = body q := by
  have hHead : Spec.bytesOf "\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"" = Rpc.envHead := by decide +kernel
  have hMid : Spec.bytesOf "\",\"params\":" = Rpc.envMid := by decide +kernel
  have hEnv : ∀ m p, Spec.envelope m p = Rpc.envelope m p := by
    intro m p; simp [Spec.envelope, Rpc.envelope, hHead, hMid]
  cases q with
  | chainId => decide +kernel
  | block t full =>
    have hFin : Spec.bytesOf "\"finalized\"" = Rpc.finalizedTag := by decide +kernel
    have hTag : ∀ t, Spec.tagText t = Rpc.tagText t := by
      intro t; cases t with
      | finalized => simp [Spec.tagText, Rpc.tagText, hFin]
      | num n =>
        have h1 : Spec.bytesOf "\"0x" = [34, 48, 120] := by decide +kernel
        have h2 : Spec.bytesOf "\"" = [34] := by decide +kernel
        simp [Spec.tagText, Rpc.tagText, h1, h2, rpc_hexNat]
    have hBool : ∀ b, Spec.boolText b = Rpc.boolText b := by
      intro b; cases b <;> decide +kernel
    have hM : Spec.bytesOf "eth_getBlockByNumber" = Rpc.mBlock := by decide +kernel
    simp [requestBody, Spec.body, hEnv, hTag, hBool, hM]
  | receipt h =>
    have hM : Spec.bytesOf "eth_getTransactionReceipt" = Rpc.mReceipt := by decide +kernel
    have h1 : Spec.bytesOf "[\"0x" = [91, 34, 48, 120] := by decide +kernel
    have h2 : Spec.bytesOf "\"]" = [34, 93] := by decide +kernel
    simp [requestBody, Spec.body, hEnv, hM, h1, h2, rpc_hexBytes]
  | nonce s =>
    have hM : Spec.bytesOf "eth_getTransactionCount" = Rpc.mNonce := by decide +kernel
    have h1 : Spec.bytesOf "[\"" = [91, 34] := by decide +kernel
    have h2 : Spec.bytesOf "\",\"finalized\"]" = [34, 44] ++ Rpc.finalizedTag ++ [93] := by decide +kernel
    simp [requestBody, Spec.body, hEnv, hM, h1, h2]

private theorem cli_trace_acc (s : State) (a : Action) (evs : List Event)
    (acc : List (Action × Event)) :
    traceAcc acc s a evs = traceAcc [] s a evs ++ acc := by
  induction evs generalizing s a acc with
  | nil => cases a <;> rfl
  | cons ev evs ih =>
    cases a <;> simp only [traceAcc, List.nil_append]
    all_goals rw [ih, ih _ _ [_]]; simp

private theorem cli_trace_cons (s : State) (a : Action) (ev : Event) (evs : List Event) :
    traceFrom s a (ev :: evs) = match a with
      | .finish _ => []
      | _ => (a, ev) :: traceFrom (step s ev).1 (step s ev).2 evs := by
  unfold traceFrom
  cases a <;> simp only [traceAcc] <;> first | rfl | rw [cli_trace_acc]; simp

private theorem cli_command {i k : Inputs} {a : Args} (u : List UInt8)
    (h₁ : parseArgs i.argv = .args a) (h₂ : parseArgs k.argv = .args {a with rpc := u})
    (ht : i.now = k.now) (hc : rpcClass a.rpc = rpcClass u) (evs : List Event) :
    run i evs = run k evs ∧
    ∀ v q ev, (Action.ask v q, ev) ∈ trace i evs → v = a.rpc ∧ rpcClass v = .ask := by
  let paired (p r : State × Action) := ∀ es,
    runFrom p.1 p.2 es = runFrom r.1 r.2 es ∧
    ∀ v q ev, (Action.ask v q, ev) ∈ traceFrom p.1 p.2 es → v = a.rpc ∧ rpcClass v = .ask
  have fin (en : Ending) : paired (finishWith i en) (finishWith k en) := by
    simp [paired, finishWith, runFrom, traceFrom, traceAcc]
  have file (s t : State) (act : Action)
      (ha : (∃ p, act = .readFile p) ∨ (∃ p, act = .hashFile p))
      (next : ∀ ev, paired (step s ev) (step t ev)) : paired (s,act) (t,act) := by
    intro es
    rcases ha with ⟨p,rfl⟩ | ⟨p,rfl⟩ <;> cases es with
    | nil => simp [traceFrom, traceAcc, runFrom]
    | cons ev es => simpa [cli_trace_cons, runFrom] using next ev es
  have move (e : Evidence) (ha : rpcClass a.rpc = .ask) (m : Move VerifyState Report) :
      paired (verifyMove i a.rpc e m) (verifyMove k u e m) := by
    intro es
    induction es generalizing m with
    | nil => cases m <;> simp [verifyMove, finishWith, traceFrom, traceAcc, runFrom]
    | cons ev es ih =>
      cases m with
      | done => exact fin _ _
      | refused => exact fin _ _
      | ask q v =>
        simp only [verifyMove, runFrom, cli_trace_cons, step, List.mem_cons]
        obtain ⟨hr,hq⟩ := ih (verifyStep v (match ev with | .answer an => an | _ => .unreachable))
        refine ⟨hr, ?_⟩
        rintro _ _ _ (he | he)
        · cases he
          exact ⟨rfl,ha⟩
        · exact hq _ _ _ he
  let b := {a with rpc := u}
  have beginV (e : Evidence) (doc : Option Document) (st : Option (List StatedTime)) :
      paired (beginVerify i a e doc st) (beginVerify k b e doc st) := by
    simp only [beginVerify, b, ← ht, ← hc]
    cases verifyStart e doc st a.back a.ahead i.now with
    | done => exact fin _
    | refused => exact fin _
    | ask q v =>
      cases ha : rpcClass a.rpc with
      | ask => exact move e ha (.ask q v)
      | refuse => exact fin _
      | unreachable => dsimp only; cases verifyStep v .unreachable <;> exact fin _
  have val (j : JsonDoc) (doc : Option Document) (sj : Option JsonDoc) :
      paired (validateThen i a j doc sj) (validateThen k b j doc sj) := by
    unfold validateThen
    split
    · exact fin _
    split
    · split
      · exact fin _
      · exact beginV _ _ _
    · exact beginV _ _ _
  have docStep (j : JsonDoc) (doc : Option Document) :
      paired (afterDocument i a j doc) (afterDocument k b j doc) := by
    simp only [afterDocument, b]
    split
    · split
      · exact fin _
      apply file _ _ _ (.inl ⟨_,rfl⟩)
      intro ev
      simp only [step]
      split
      · split
        · split
          · exact fin _
          · exact val _ _ _
        · exact fin _
      · exact fin _
    · exact val _ _ _
  have evidence (j : JsonDoc) : paired (afterEvidence i a j) (afterEvidence k b j) := by
    simp only [afterEvidence, b]
    split
    · apply file _ _ _ (.inr ⟨_,rfl⟩)
      intro ev
      simp only [step]
      split
      · exact docStep _ _
      · exact fin _
    · repeat' first | exact docStep _ _ | exact fin _ | split
  have initial : paired (start i) (start k) := by
    simp only [start, h₁, h₂]
    apply file _ _ _ (.inl ⟨_,rfl⟩)
    intro ev
    simp only [step]
    split
    · split
      · exact evidence _
      · exact fin _
    · exact fin _
  exact initial evs

/-- **X11.** Two argument lists parsed alike except for `--rpc` end alike on the
same events when both URLs have the same class (ask, unreachable or refuse).
Two URLs that are never asked can have different classes. -/
theorem X11 {argv₁ argv₂ : List (List UInt8)} {a₁ a₂ : Args} {now : Moment} {evs : List Event}
    (h₁ : parseArgs argv₁ = .args a₁) (h₂ : parseArgs argv₂ = .args a₂)
    (hsame : a₂ = { a₁ with rpc := a₂.rpc }) (hadm : rpcClass a₁.rpc = rpcClass a₂.rpc) :
    run ⟨argv₁, now⟩ evs = run ⟨argv₂, now⟩ evs := by
  exact (cli_command a₂.rpc (i := ⟨argv₁,now⟩) (k := ⟨argv₂,now⟩)
    h₁ (h₂.trans (congrArg Parsed.args hsame)) rfl hadm evs).1

private theorem cli_time (e : Evidence) (doc : Option Document) (st : Option (List StatedTime))
    (back ahead : Nat) (now : Moment) (ans : List Answer) :
    verifyRun e doc st back ahead now ans =
      (verifyRun e doc st back ahead 0 ans).map (fun r =>
        {r with chain := {r.chain with checkedAt := r.chain.checkedAt.map (fun _ => now)}}) := by
  let report (r : Report) :=
    {r with chain := {r.chain with checkedAt := r.chain.checkedAt.map (fun _ => now)}}
  let state (s : VerifyState) : VerifyState :=
    {s with ctx := {s.ctx with now := now}, stage := match s.stage with
      | .fresh w loc fs f => .fresh w loc {fs with checkedAt := now} f
      | t => t}
  let shift : Move VerifyState Report → Move VerifyState Report := fun m => match m with
    | .ask q s => .ask q (state s)
    | .done r s => .done (report r) (state s)
    | .refused why s => .refused why (state s)
  have hf (c : VerifyCtx) (loc : Option Located) (fs : ChainFacts) (x : FreshEnd) (w : Nat) :
      afterFresh {c with now := now} loc {fs with checkedAt := now} x w =
        shift (afterFresh c loc fs x w) := by
    cases x with
    | verdict =>
      simp only [afterFresh, verdictChain]
      repeat' first | rfl | split
    | valid blk =>
      rcases c with ⟨e,d,st,back,ahead,t,tx,inc,cid,raw,n,i,s20,pl⟩
      simp only [afterFresh, validChain]
      by_cases hb : e.kind = .evidence ∧ awareAt inc.blockTime (↑(blk.timestamp * 1000000)) = false
      · rw [ite_eq_left hb, ite_eq_left hb]
        rfl
      · rw [ite_eq_right hb, ite_eq_right hb]
        cases st with
        | none => rfl
        | some starts =>
          dsimp only
          cases startBy (↑(blk.timestamp * 1000000)) starts with
          | none => rfl
          | some b => cases b <;> rfl
  have fresh (c : VerifyCtx) (loc : Option Located) (env : FreshEnv) (fs : ChainFacts) (w : Nat) :
      freshFrom {c with now := now} loc env {fs with checkedAt := now} w =
        shift (freshFrom c loc env fs w) := by
    unfold freshFrom
    cases freshStart env <;> first | rfl | exact hf _ _ _ _ _
  have hl (c : VerifyCtx) (x : LocateEnd) (w : Nat) :
      afterLocate {c with now := now} x w = shift (afterLocate c x w) := by
    cases x with
    | verdict =>
      simp only [afterLocate, verdictChain]
      repeat' first | rfl | split
    | found l =>
      simp only [afterLocate, freshEnvFor]
      exact fresh c (some l) _ ⟨c.cid,l.txHash,l.number,l.blockHash,c.now,some (l.time * 1000000)⟩ w
  have hi (c : VerifyCtx) (x : IdentityEnd) (w : Nat) :
      afterIdentity {c with now := now} x w = shift (afterIdentity c x w) := by
    cases x <;> simp only [afterIdentity, locateEnvFor, freshEnvFor, Move.within]
    repeat' first | rfl | exact fresh c none _ c.facts w | exact hl _ _ _ | split
  have hs (s : VerifyState) (a : Answer) :
      verifyStep (state s) a = shift (verifyStep s a) := by
    rcases s with ⟨w,c,stage⟩
    cases stage <;> simp only [verifyStep, state, Move.within]
    repeat' first | rfl | exact hi _ _ _ | exact hl _ _ _ | exact hf _ _ _ _ _ | split
  have hstart : verifyStart e doc st back ahead now = shift (verifyStart e doc st back ahead 0) := by
    simp only [verifyStart, Move.within]
    repeat' first | rfl | exact hi _ _ _ | split
  have hd (m : Move VerifyState Report) (as : List Answer) (acc : List Question) :
      drive verifyStep VerifyState.work (shift m) as acc =
        (drive verifyStep VerifyState.work m as acc).map report := by
    induction as generalizing m acc with
    | nil => cases m <;> rfl
    | cons a as ih =>
      cases m with
      | ask q s =>
        simp only [shift, drive, hs]
        exact ih _ _
      | _ => rfl
  rw [verifyRun, verifyRun, hstart]
  exact hd _ _ _

/-- **X12** (`now` reaches only `checkedAt`). Two moments give the same run but for the result's
`checkedAt`. -/
theorem X12 {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now₁ now₂ : Moment} {ans : List Answer} :
    (verifyRun e doc st back ahead now₁ ans).map dropCheckedAt =
      (verifyRun e doc st back ahead now₂ ans).map dropCheckedAt := by
  rw [cli_time, cli_time e doc st back ahead now₂]
  cases verifyRun e doc st back ahead 0 ans <;> rfl

/-- **X12** (what `checkedAt` is). It is absent, or `now`. -/
theorem X12_checkedAt {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {r : Report} {qs : List Question} {w : Nat}
    (h : verifyRun e doc st back ahead now ans = .done r qs w) :
    r.chain.checkedAt = none ∨ r.chain.checkedAt = some now := by
  rw [cli_time] at h
  generalize verifyRun e doc st back ahead 0 ans = vr at h
  cases vr with
  | done r' =>
    simp only [SubRun.map] at h
    cases h
    simp only
    cases r'.chain.checkedAt <;> simp
  | _ => contradiction

/-! **X13** is R9.c (`R9c_rpcError`, `R9c_result`, `R9c_slice`). -/

private theorem hex_tail (m : Option Nat) (cs acc : List Nat) (k : Nat)
    (hk : m.all (fun n => decide (k ≤ n)) = true) :
    cs.foldlM (prefixedHexStep m) (k + 2, acc) =
      if m.all (fun n => decide (k + cs.length ≤ n)) ∧ (cs.map lowerC).all isHexLower = true
      then some (k + cs.length + 2, (cs.map lowerC).reverse ++ acc) else none := by
  induction cs generalizing acc k with
  | nil => simp [hk]
  | cons c cs ih =>
    rw [List.foldlM_cons]
    have step : prefixedHexStep m (k+2, acc) c =
        if m.all (fun n => decide (k < n)) ∧ isHexLower (lowerC c) = true
        then some (k+1+2, lowerC c :: acc) else none := by
      simp [prefixedHexStep, show lowerCode = lowerC from rfl, show isHexCode = isHexLower from rfl]
    rw [step, List.length_cons, List.map_cons, List.all_cons, List.reverse_cons, List.append_assoc,
      show k + (cs.length + 1) = k + 1 + cs.length by omega]
    split
    next h =>
      have h' : m.all (fun n => decide (k+1 ≤ n)) = true := h.1
      simp [ih _ _ h', h.2]
    next h =>
      cases m <;> simp_all only [Option.all, decide_eq_true_eq, Bool.and_eq_true, true_and,
        Option.bind_eq_bind, Option.bind_none] <;> split <;> first | rfl | exfalso; grind

private theorem hex_digits {d : JsonDoc} {cs : List Nat} (h : Holds d (.str cs)) (m : Option Nat) :
    hexDigitsOf m d =
      match cs.map lowerC with
      | 48 :: 120 :: ds =>
        if m.all (fun n => decide (ds.length ≤ n)) ∧ ds.all isHexLower = true then some ds else none
      | _ => none := by
  unfold hexDigitsOf
  rw [slice_foldStr h]
  cases cs with
  | nil => rfl
  | cons c cs =>
    cases cs with
    | nil =>
      by_cases hc : lowerC c = 48 <;>
        simp [strOf, prefixedHexStep, show lowerCode = lowerC from rfl, hc]
    | cons x cs =>
      have ht := hex_tail m cs [] 0 (by cases m <;> simp)
      simp only [Nat.zero_add, List.append_nil] at ht
      have e : prefixedHexStep m (0, []) c = if lowerC c = 48 then some (1, []) else none := rfl
      have e' : prefixedHexStep m (1, []) x = if lowerC x = 120 then some (2, []) else none := rfl
      by_cases hc : lowerC c = 48 <;> by_cases hx : lowerC x = 120 <;>
        simp [strOf, e, e', hc, hx, ht] <;> split <;> simp_all
      next h => rw [← h.2.1, ← h.2.2]; simp

/-- **X14** (quantity). -/
theorem X14_quantity {d : JsonDoc} {v : Json} (h : Holds d v) : quantity d = quantityOf v := by
  cases v <;> try rfl
  case' str cs =>
    rw [quantity, hex_digits h, quantityOf]
    generalize cs.map lowerC = ds
    symm
    split
    next rest =>
      by_cases he : rest.length ≤ 64 ∧ rest.all isHexLower = true
      · simp only [Option.all, decide_eq_true_eq, he.1, he.2, true_and, and_true, ↓reduceIte]
        rfl
      · have ne : rest ≠ [48] := by rintro rfl; exact he (by decide)
        simp only [Option.all, decide_eq_true_eq, ite_eq_right he, ne, false_or]
        split <;> first | rfl | grind
    next => grind
  all_goals simp [quantity, hexDigitsOf, slice_foldStr h, strOf, quantityOf]

private theorem hex_loop (cs : List Nat) (acc : List UInt8) :
    hexCodesBytesLoop cs acc = acc.reverse ++ hexBytesOf cs := by
  induction cs, acc using hexCodesBytesLoop.induct with
  | case1 a b cs acc ih =>
    rw [hexCodesBytesLoop, ih, List.reverse_cons, List.append_assoc, hexBytesOf]
    rfl
  | case2 cs acc h =>
    rw [hexCodesBytesLoop.eq_2 _ _ h, hexBytesOf.eq_2 _ h, List.append_nil]

private theorem hex_bytes (cs : List Nat) : hexCodesBytes cs = hexBytesOf cs := by
  rw [hexCodesBytes, hex_loop]
  rfl

/-- **X14** (hash). -/
theorem X14_hash32 {d : JsonDoc} {v : Json} (h : Holds d v) : hash32 d = hash32Of v := by
  cases v <;> try rfl
  case' str cs =>
    rw [hash32, hex_digits h, hash32Of]
    generalize cs.map lowerC = ds
    symm
    split
    next rest =>
      by_cases he : rest.length = 64 ∧ rest.all isHexLower = true
      · simp [he.1, he.2, hex_bytes]
      · simp only [Option.all, decide_eq_true_eq, ite_eq_right he]
        grind
    next => grind
  all_goals simp [hash32, hexDigitsOf, slice_foldStr h, strOf, hash32Of]

/-- **X14** (data). -/
theorem X14_data {d : JsonDoc} {v : Json} (h : Holds d v) : data d = dataOf v := by
  cases v <;> try rfl
  case' str cs =>
    rw [data, hex_digits h, dataOf]
    generalize cs.map lowerC = ds
    symm
    split
    next rest =>
      by_cases he : rest.length % 2 = 0 ∧ rest.all isHexLower = true
      · simp [he.1, he.2, hex_bytes]
      · simp only [Option.all, true_and, ite_eq_right he]
        grind
    next => grind
  all_goals simp [data, hexDigitsOf, slice_foldStr h, strOf, dataOf]

/-- **X14** (address). -/
theorem X14_address {d : JsonDoc} {v : Json} (h : Holds d v) : address d = addressOf v := by
  cases v <;> try rfl
  case' str cs =>
    rw [address, hex_digits h, addressOf]
    generalize cs.map lowerC = ds
    symm
    split
    next rest =>
      by_cases he : rest.length = 40 ∧ rest.all isHexLower = true
      · simp [he.1, he.2]
      · simp only [Option.all, decide_eq_true_eq, ite_eq_right he]
        grind
    next => grind
  all_goals simp [address, hexDigitsOf, slice_foldStr h, strOf, addressOf]

private theorem chain_field {d : JsonDoc} {kvs} (h : Holds d (.obj kvs))
    (k : List UInt8) (s : String) (ha : ∀ b ∈ k, b < 128) (he : k.map UInt8.toNat = codesOf s) :
    Option.Rel Holds (d.field k) ((Json.obj kvs).field (codesOf s)) := by
  rw [← he]
  cases e : d.field k with
  | none => rw [(doc_field h k ha).1 e]; exact .none
  | some x =>
    obtain ⟨_, v, hv, hx⟩ := (doc_field h k ha).2 x e
    rw [hv]
    exact .some hx

private theorem chain_at {d : JsonDoc} {kvs} (h : Holds d (.obj kvs))
    {α : Type} {f : JsonDoc → Option α} {g : Json → Option α}
    (hf : ∀ {e v}, Holds e v → f e = g v) (hn : g .null = none)
    (k : List UInt8) (s : String) (ha : ∀ b ∈ k, b < 128) (he : k.map UInt8.toNat = codesOf s) :
    (d.field k).bind f = g (get (.obj kvs) s) := by
  unfold Spec.get
  have hr := chain_field h k s ha he
  generalize d.field k = a, (Json.obj kvs).field (codesOf s) = b at hr ⊢
  cases hr with
  | none => exact hn.symm
  | some hx => exact hf hx

private theorem checked_items {d : JsonDoc} {xs} (h : Holds d (.arr xs))
    {α : Type} (f : JsonDoc → Option JsonDoc) (g : JsonDoc → Option α) (r : Json → Option α)
    (hf : ∀ e, f e = if (g e).isSome then some e else none)
    (hg : ∀ {e v}, Holds e v → g e = r v) :
    Option.Rel (fun ds ys => optAll (ds.map g) = some ys)
      (d.mapItems f) (optAll (xs.map r)) := by
  obtain ⟨ps,rfl,hrel,hf₀,hi⟩ := slice_mapItems h
  rw [hi]
  clear hi h hf₀
  induction ps with
  | nil => exact .some rfl
  | cons p ps ih =>
    obtain ⟨hp,ht⟩ := List.forall_mem_cons.mp hrel
    specialize ih ht
    simp only [List.map_cons, hf p.1, hg hp]
    cases e : r p.2 with
    | none => exact .none
    | some a =>
      simp only [Option.isSome_some, ↓reduceIte, optAll]
      generalize optAll (ps.map (fun p => f p.1)) = l, optAll ((ps.map Prod.snd).map r) = m at ih ⊢
      cases ih with
      | none => exact .none
      | some he => exact .some (by simp [optAll, hg hp, e, he])

private theorem no_items {d : JsonDoc} {α : Type} (ha : d.isArray = false)
    (f : JsonDoc → Option α) : d.mapItems f = none := by
  unfold JsonDoc.isArray at ha
  simp [JsonDoc.mapItems, JsonDoc.foldItems, ha]

private theorem block_base {d : JsonDoc} {kvs} (h : Holds d (.obj kvs)) :
    (match d.field kBaseFeePerGas with
     | none => true
     | some b => b.isNull || (quantity b).isSome) =
    (match get (.obj kvs) "baseFeePerGas" with
     | .null => true
     | b => (quantityOf b).isSome) := by
  have hr := chain_field h kBaseFeePerGas "baseFeePerGas" (by decide) (by decide)
  unfold Spec.get
  generalize d.field kBaseFeePerGas = a, (Json.obj kvs).field (codesOf "baseFeePerGas") = b at hr ⊢
  cases hr with
  | none => rfl
  | some hv =>
    dsimp only
    rw [X14_quantity hv, (slice_kinds hv).2.2.2.1]
    rename_i _ v
    cases v <;> rfl

private theorem block_checked {d : JsonDoc} {v : Json} (h : Holds d v) :
    viewRead blockView (readBlock d) = blockOf v ∧
    ∀ b, readBlock d = .ok b → (blockView b).isSome = true := by
  cases v <;> simp only [readBlock, doc_isNull h, reduceCtorEq, ↓reduceIte]
  case null => exact ⟨rfl, by simp⟩
  case obj kvs =>
    simp only [blockOf]
    unfold quantityAt hash32At
    have ht := chain_field h kTransactions "transactions" (by decide) (by decide)
    generalize d.field kTransactions = a, (Json.obj kvs).field (codesOf "transactions") = b at ht ⊢
    cases ht with
    | none => exact ⟨rfl, by simp⟩
    | some hx =>
      dsimp only
      rw [chain_at h X14_quantity rfl kNumber "number" (by decide) (by decide),
        chain_at h X14_hash32 rfl kHash "hash" (by decide) (by decide),
        chain_at h X14_quantity rfl kTimestamp "timestamp" (by decide) (by decide)]
      have eb := block_base h
      rename_i txs x
      cases x
      case arr xs =>
        have hr := checked_items hx hashEntry hash32 hash32Of (fun _ => rfl) X14_hash32
        dsimp only
        generalize txs.mapItems hashEntry = u, optAll (xs.map hash32Of) = z at hr ⊢
        cases hr with
        | none => simp [viewRead]
        | some he =>
          generalize quantityOf (get _ "number") = n, hash32Of (get _ "hash") = bh,
            quantityOf (get _ "timestamp") = ts
          cases n <;> cases bh <;> cases ts <;> try exact ⟨rfl, by simp⟩
          dsimp only
          have finish (a b : Bool) (eq : a = b) (n t : Nat) (bh : List UInt8)
              (ds : List JsonDoc) (hs : List (List UInt8)) (ok : optAll (ds.map hash32) = some hs) :
              let x : Read Block := if a ∧ t ≤ maxTimestamp then .ok ⟨n,bh,t,ds⟩ else .malformed
              viewRead blockView x = (if b ∧ t ≤ maxTimestamp then .ok (n,bh,t,hs) else .malformed) ∧
                ∀ z, x = .ok z → (blockView z).isSome = true := by
            subst b
            dsimp only
            split <;> simp [viewRead, blockView, ok]
          exact finish _ _ eb _ _ _ _ _ he
      all_goals
        rw [no_items (show txs.isArray = false from (slice_kinds hx).2.1)]
        simp [viewRead]
  all_goals
    rw [no_field (show d.isObject = false from (slice_kinds h).2.2.1)]
    exact ⟨rfl, by simp⟩

/-- **X14** (block). `readBlock` is `_block` under the strict subset. -/
theorem X14_block {d : JsonDoc} {v : Json} (h : Holds d v) : viewRead blockView (readBlock d) = blockOf v := by
  exact (block_checked h).1

/-- **X14** (a block's listed hash). -/
theorem X14_txAt (b : Block) (i : Nat) : b.txAt i = (b.transactions[i]?).bind hash32 := by
  rfl

private theorem listed_checked {d : JsonDoc} {v : Json} (h : Holds d v) :
    (readListed d).map listedView = listedOf v := by
  cases v <;> simp only [readListed, (slice_kinds h).2.2.1, Bool.false_eq_true, ↓reduceIte] <;> try rfl
  rename_i kvs
  rw [listedOf]
  unfold quantityAt hash32At addressAt
  rw [chain_at h X14_hash32 rfl kHash "hash" (by decide) (by decide),
    chain_at h X14_address rfl kFrom "from" (by decide) (by decide),
    chain_at h X14_quantity rfl kNonce "nonce" (by decide) (by decide)]
  have ht := chain_field h kType "type" (by decide) (by decide)
  generalize d.field kType = a, (Json.obj kvs).field (codesOf "type") = b at ht ⊢
  generalize hash32Of (get _ "hash") = bh, addressOf (get _ "from") = ad,
    quantityOf (get _ "nonce") = n
  cases ht with
  | none => cases bh <;> cases ad <;> cases n <;> rfl
  | some hv =>
    dsimp only
    rw [X14_quantity hv]
    rename_i _ x
    cases bh <;> cases ad <;> cases n <;> cases quantityOf x <;> rfl

private theorem full_checked {d : JsonDoc} {v : Json} (h : Holds d v) :
    viewRead fullBlockView (readFullBlock d) = fullBlockOf v ∧
    ∀ b, readFullBlock d = .ok b → (fullBlockView b).isSome = true := by
  cases v <;> simp only [readFullBlock, doc_isNull h, reduceCtorEq, ↓reduceIte]
  case null => exact ⟨rfl, by simp⟩
  case obj kvs =>
    simp only [fullBlockOf]
    unfold quantityAt hash32At
    have ht := chain_field h kTransactions "transactions" (by decide) (by decide)
    generalize d.field kTransactions = a, (Json.obj kvs).field (codesOf "transactions") = b at ht ⊢
    cases ht with
    | none => exact ⟨rfl, by simp⟩
    | some hx =>
      dsimp only
      rw [chain_at h X14_quantity rfl kNumber "number" (by decide) (by decide),
        chain_at h X14_hash32 rfl kHash "hash" (by decide) (by decide),
        chain_at h X14_quantity rfl kTimestamp "timestamp" (by decide) (by decide)]
      rename_i txs x
      cases x
      case arr xs =>
        have hr := checked_items hx listedEntry (fun d => (readListed d).map listedView)
          listedOf (by intro e; simp [listedEntry]) listed_checked
        dsimp only
        generalize txs.mapItems listedEntry = u, optAll (xs.map listedOf) = z at hr ⊢
        cases hr with
        | none => simp [viewRead]
        | some he =>
          generalize quantityOf (get _ "number") = n, hash32Of (get _ "hash") = bh,
            quantityOf (get _ "timestamp") = ts
          cases n <;> cases bh <;> cases ts <;> try exact ⟨rfl, by simp⟩
          dsimp only
          split <;> simp [viewRead, fullBlockView, he]
      all_goals
        rw [no_items (show txs.isArray = false from (slice_kinds hx).2.1)]
        simp [viewRead]
  all_goals
    rw [no_field (show d.isObject = false from (slice_kinds h).2.2.1)]
    exact ⟨rfl, by simp⟩

/-- **X14** (full block). -/
theorem X14_fullBlock {d : JsonDoc} {v : Json} (h : Holds d v) :
    viewRead fullBlockView (readFullBlock d) = fullBlockOf v := by
  exact (full_checked h).1

/-- **X14** (listed transaction). -/
theorem X14_listed {d : JsonDoc} {v : Json} (h : Holds d v) : (readListed d).map listedView = listedOf v := by
  exact listed_checked h

/-- **X14** (receipt). -/
theorem X14_receipt {d : JsonDoc} {v : Json} (h : Holds d v) : viewRead receiptView (readReceipt d) = receiptOf v := by
  cases v <;> simp only [readReceipt, (slice_kinds h).2.2.1, (slice_kinds h).2.2.2.1,
    Bool.false_eq_true, ↓reduceIte] <;> try rfl
  rename_i kvs
  rw [receiptOf]
  unfold quantityAt hash32At
  rw [chain_at h X14_hash32 rfl kTransactionHash "transactionHash" (by decide) (by decide),
    chain_at h X14_quantity rfl kStatus "status" (by decide) (by decide),
    chain_at h X14_quantity rfl kBlockNumber "blockNumber" (by decide) (by decide),
    chain_at h X14_hash32 rfl kBlockHash "blockHash" (by decide) (by decide),
    chain_at h X14_quantity rfl kTransactionIndex "transactionIndex" (by decide) (by decide),
    chain_at h X14_quantity rfl kGasUsed "gasUsed" (by decide) (by decide),
    chain_at h X14_quantity rfl kEffectiveGasPrice "effectiveGasPrice" (by decide) (by decide)]
  split <;> split <;> simp only [viewRead, receiptView] <;> grind

/-- **X15.** A listed transaction's signed bytes are accepted only if their Keccak-256 is its
stated hash. -/
theorem X15 {l : Listed} {raw : List UInt8} (h : l.signed = .bytes raw) : Keccak.keccak256 raw = l.hash := by
  unfold Listed.signed at h
  split at h
  · exact Signed.noConfusion h
  · split at h
    · exact Signed.noConfusion h
    · split at h
      · exact Signed.noConfusion h
      · split at h
        · exact Signed.noConfusion h
        · dsimp only at h
          split at h
          · exact Signed.noConfusion h
          · split at h
            · rename_i hk
              injection h with h
              subst h
              exact hk
            · exact Signed.noConfusion h

private theorem x14_hex_digit {c : Nat} (h : isHexLower (lowerC c) = true) :
    ∃ n, hexVal c.toUInt8 = some n := by
  simp [isHexLower, lowerC] at h
  simp only [hexVal, UInt8.le_iff_toNat_le, Nat.toUInt8_eq, UInt8.toNat_ofNat', UInt8.toNat_ofNat]
  repeat' split
  all_goals first | exact ⟨_, rfl⟩ | split at h <;> simp at h <;> omega

private theorem x14_hex_pairs {cs : List Nat} {n : Nat} (hl : cs.length = 2 * n)
    (ha : cs.all (fun c => isHexLower (lowerC c)) = true) :
    ∃ bs, hexBytes (asciiOf cs) = some bs ∧ bs.length = n := by
  induction n generalizing cs with
  | zero =>
    simp at hl
    subst cs
    exact ⟨[], rfl, rfl⟩
  | succ n ih =>
    rcases cs with _ | ⟨a, _ | ⟨b, cs⟩⟩ <;>
      simp only [List.length_nil, List.length_cons] at hl <;> try omega
    simp only [List.all_cons, Bool.and_eq_true] at ha
    obtain ⟨x, hx⟩ := x14_hex_digit ha.1
    obtain ⟨y, hy⟩ := x14_hex_digit ha.2.1
    obtain ⟨bs, hb, hn⟩ := ih (cs := cs) (by omega) ha.2.2
    unfold asciiOf at hb ⊢
    rw [List.map_cons, List.map_cons, hexBytes, hx, hy, hb]
    exact ⟨_, rfl, congrArg Nat.succ hn⟩

private theorem x14_signed_sender {v : Json} {t : SignedTx} (h : signedTxOf v = some t) :
    ∃ s20, senderBytes t = some s20 ∧ s20.length = 20 := by
  cases v <;> simp only [signedTxOf] at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hs
  cases h
  obtain ⟨_, _, hd⟩ := Option.bind_eq_some_iff.mp hs
  unfold addressText at hd
  split at hd <;> try contradiction
  rename_i cs _
  split at hd <;> try contradiction
  rename_i hc
  cases hd
  exact x14_hex_pairs (cs := cs) (n := 20) hc.1 hc.2

/-- For evidence that the file validator accepts, the sender's digits decode, to 20 bytes: the
condition `senderBytes t = some s20` of the statements about `verifyRun` excludes no file. Source:
protocol.py:27, 82. -/
theorem sender_of_evidence {v : Json} {e : Evidence} {t : SignedTx} (hv : evidenceOf v = some e)
    (ht : e.transaction = some t) : ∃ s20, senderBytes t = some s20 ∧ s20.length = 20 := by
  cases v <;> simp only [evidenceOf] at hv <;> try contradiction
  split at hv <;> try contradiction
  split at hv <;> try contradiction
  rename_i txEq _ _ _
  split at hv <;> try contradiction
  cases hv
  dsimp only at ht
  rw [ht] at txEq
  unfold optField at txEq
  split at txEq <;> try solve | cases txEq
  obtain ⟨_, hs, he⟩ := Option.map_eq_some_iff.mp txEq
  cases he
  exact x14_signed_sender hs

/-- A commitment that matches has a payload: the condition `payload e.commitment = .ok pl` of the
statements about `verifyRun` follows from `Matches e`. -/
theorem payload_of_matches {e : Evidence} (hm : Matches e) : ∃ pl, payload e.commitment = .ok pl := by
  exact x13_payload hm

/-- **X16** (verify). A provider on another network (another chain id, or a missing or other
genesis block when the file pins one) is `wrong_network` at verify's own identity check, after
those questions only. `hs` holds for every evidence the file validator accepts
(`sender_of_evidence`). -/
theorem X16_verify {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {t : SignedTx} {inc : Inclusion}
    {cid n i : Nat} {raw s20 : List UInt8} {qs₀ : List Question} {w₀ : Nat}
    (hp : Prepared e st t inc cid raw n i) (hs : senderBytes t = some s20)
    (hid : identityRun cid e.network.genesisHash ans = .done .mismatch qs₀ w₀) :
    ∃ r w, verifyRun e doc st back ahead now ans = .done r qs₀ w ∧
      r.chain.status = .unavailable ∧ r.chain.reason = some .wrongNetwork := by
  obtain ⟨ht, hi, hm, hst, hc, hr, hn, hj⟩ := hp
  obtain ⟨hm', hst'⟩ := x13_precheck hm hst
  obtain ⟨pl, hpl⟩ := payload_of_matches hm
  simp only [machine_verify, verifyOf, ht, hi, hm', hst', Bool.true_eq_false,
    Bool.false_eq_true, ↓reduceIte, hc, hr, hn, hj, hs, hpl, hid]
  exact ⟨_, w₀, rfl, rfl, rfl⟩

/-- **X16** (fresh_check). The same mismatch at fresh_check's own identity check is
`provider_unreachable` (checks.py:42 catches `ChainUnavailable("provider_identity")`). Source:
checks.py:30-43. -/
theorem X16_fresh {env : FreshEnv} {ans : List Answer} {t : Transaction.Checked}
    {qs₀ : List Question} {w₀ : Nat}
    (hchk : Transaction.check env.raw env.chainId env.sender (some env.expected) = .ok t)
    (hhash : t.hash = env.txHash)
    (hid : identityRun env.chainId env.genesis ans = .done .mismatch qs₀ w₀) :
    ∃ w, freshCheckRun env ans = .done (.verdict ⟨.unavailable, .providerUnreachable⟩) qs₀ w := by
  refine ⟨1, ?_⟩
  rw [fresh_spec, freshOf, hchk, ← identity_spec, hid]
  simp [hhash]

/-- **X17** (the window). Arguments the run proceeds with have `--search-back` and
`--search-ahead` within 0..7200. -/
theorem X17_range {argv : List (List UInt8)} {a : Args} (h : parseArgs argv = .args a) :
    a.back ≤ searchMost ∧ a.ahead ≤ searchMost := by
  unfold parseArgs at h
  split at h
  · exact BProof.finish_range h
  · cases h
  · cases h

/-- **X17** (before any file). An argparse error (the range error of:162 included) and help end
the run before any file is read; with arguments, the first action reads the evidence. -/
theorem X17_start (i : Inputs) :
    (∀ m, parseArgs i.argv = .usage m → (start i).2 = .finish (.usage m)) ∧
    (parseArgs i.argv = .help → (start i).2 = .finish .help) ∧
    (∀ a, parseArgs i.argv = .args a → (start i).2 = .readFile a.evidence) := by
  exact ⟨fun m h => by rw [start,h]; rfl, fun h => by rw [start,h]; rfl,
    fun a h => by rw [start,h]⟩

/-- **X18** (rendering). For any supplied location bytes, rendering `.notEvidence`
gives exit 1, empty stdout and the `notEvidenceText` sentence containing those bytes on stderr.
This proves the template only. It provides no guarantee of field provenance, exclusion of values
or agreement with Pydantic's selection of a location, even for one error. T4b compares the
selected bytes separately. -/
theorem X18_render (loc : List UInt8) :
    render (.notEvidence loc) = { exit := 1, stdout := [], stderr := notEvidenceText loc } := by
  simp only [render, notEvidenceText, List.append_assoc]
  rfl

private def documentArgs (pdf sha : Option (List UInt8)) : Prop :=
  (pdf = none ∨ sha = none) ∧ pdf ≠ some [] ∧ sha ≠ some []

private theorem cli_store_exclusive {s t : Cli.Seen} {act : Cli.Act} {v : List UInt8}
    (e : documentArgs s.pdf s.sha256) (h : Cli.store s act v = .reading t) :
    documentArgs t.pdf t.sha256 := by
  unfold documentArgs at *
  cases act <;> simp only [Cli.store] at h
  all_goals try contradiction
  all_goals repeat' split at h
  all_goals first | contradiction | (cases h; simp_all)

private theorem cli_cluster_ne (x : List UInt8) (s : Cli.Seen) : Cli.cluster x ≠ .reading s := by
  induction x using Cli.cluster.induct <;> simp_all [Cli.cluster]

private theorem cli_exclusive {s t : Cli.Seen} {items : List (Cli.Kind × List UInt8)}
    (e : documentArgs s.pdf s.sha256) (h : Cli.consume s items = .reading t) :
    documentArgs t.pdf t.sha256 := by
  induction s, items using Cli.consume.induct
  all_goals rw [Cli.consume.eq_def] at h
  all_goals try contradiction
  case case15 a x c h1 h2 s' hs ih =>
    apply ih (cli_store_exclusive e hs)
    simpa only [h1, h2, hs] using h
  case case17 hs ih =>
    apply ih (cli_store_exclusive e hs)
    simpa only [hs] using h
  all_goals try simp_all only [↓reduceIte, Cli.takeEvidence, Cli.Went.reading.injEq,
    cli_cluster_ne, Bool.false_eq_true]
  all_goals first | contradiction | exact cli_store_exclusive e h

private theorem parsed_documents {argv : List (List UInt8)} {a : Args} (h : parseArgs argv = .args a) :
    (a.pdf = none ∨ a.sha256 = none) ∧ a.pdf ≠ some [] ∧ a.sha256 ≠ some [] := by
  unfold parseArgs at h
  split at h
  · rename_i s hs
    have he := cli_exclusive ⟨.inl rfl, by simp [Cli.Seen.empty]⟩ hs
    unfold Cli.finish at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    cases h
    exact he
  · cases h
  · cases h

/-- **X36**. No accepted command line selects both a PDF and a digest.
This covers repeated options, the empty string, joined values and options in
either order, without the argsShape restriction. -/
theorem X36_exclusive {argv : List (List UInt8)} {a : Args} (h : parseArgs argv = .args a) :
    a.pdf = none ∨ a.sha256 = none := by
  exact (parsed_documents h).1

/-- A7. Every accepted argument list has nonempty document values.
This also covers arguments outside argsShape. -/
theorem A7_nonempty {argv : List (List UInt8)} {a : Args} (h : parseArgs argv = .args a) :
    a.pdf ≠ some [] ∧ a.sha256 ≠ some [] := (parsed_documents h).2

private theorem cli_files {i : Inputs} {a : Args} {evs : List Event} {acts : List (Action × Event)}
    {j : JsonDoc} {doc : Option Document} {sj : Option JsonDoc}
    (ha : parseArgs i.argv = .args a) (hf : FilesOk a evs acts j doc sj) (tail : List Event) :
    let m := validateThen i a j doc sj
    run i (evs ++ tail) = runFrom m.1 m.2 tail ∧
    trace i (evs ++ tail) = acts ++ traceFrom m.1 m.2 tail := by
  obtain ⟨b,ed,ad,es,asig,rfl,rfl,hscan,hd,hs⟩ := hf
  have hs' :
      let m := afterDocument i a j doc
      let v := validateThen i a j doc sj
      runFrom m.1 m.2 (es ++ tail) = runFrom v.1 v.2 tail ∧
      traceFrom m.1 m.2 (es ++ tail) = asig ++ traceFrom v.1 v.2 tail := by
    rcases hs with ⟨p,bs,js,hp,hne,rfl,rfl,hb,hn,rfl⟩ | ⟨hp,rfl,rfl,rfl⟩
    · simp only [afterDocument, hp, hne, ↓reduceIte, List.cons_append, List.nil_append,
        runFrom, cli_trace_cons, step, hb, hn, Bool.false_eq_true, and_self]
    · simp [afterDocument, hp]
  simp only [run, trace, start, ha, List.cons_append, List.nil_append, List.append_assoc,
    runFrom, cli_trace_cons, step, hscan, List.cons.injEq, true_and]
  rcases hd with ⟨p,dg,hp,hne,rfl,rfl,rfl⟩ | ⟨hp,rfl,rfl,hd⟩
  · simpa only [afterEvidence, hp, hne, ↓reduceIte, List.cons_append, List.nil_append,
      runFrom, cli_trace_cons, step, List.cons.injEq, true_and] using hs'
  · rcases hd with ⟨t,dg,ht,htne,hdg,rfl⟩ | ⟨ht,rfl⟩
    · simpa [afterEvidence, hp, ht, hdg] using hs'
    · simpa [afterEvidence, hp, ht] using hs'

/-- **X18** (validation failure). Given parsed arguments and successful file steps
(`FilesOk`), if `validateEvidence` returns `.error loc`, the run ends with `.notEvidence loc`.
The trace contains just those file steps, before any provider question. The location comes
from the validation hypothesis. -/
theorem X18_run {i : Inputs} {a : Args} {evs : List Event} {acts : List (Action × Event)}
    {j : JsonDoc} {doc : Option Document} {sj : Option JsonDoc} {loc : List UInt8}
    (hargs : parseArgs i.argv = .args a) (hf : FilesOk a evs acts j doc sj)
    (hev : validateEvidence j = .error loc) :
    run i evs = some (.notEvidence loc) ∧ trace i evs = acts := by
  simpa [validateThen, hev, finishWith, runFrom, traceFrom, traceAcc] using cli_files hargs hf []

/-- **X19.** The digest of a file hashed in chunks is the SHA-256 of the whole file, whatever the
chunks. -/
theorem X19 (chunks : List ByteArray) :
    (chunks.foldl Sha256Stream.update Sha256Stream.init).final = sha256 (chunks.map ByteArray.toList).flatten := by
  -- D's proof, in the tree (Checker/Sha256StreamLemmas.lean)
  exact Sha256Stream.final_foldl_update chunks

private theorem rv_matches {e : Evidence} (hm : Matches e) : matchesB e = true := by
  unfold Matches at hm
  simp [matchesB, hm]

private theorem rv_starts {st : Option (List StatedTime)} (hst : st ≠ some []) :
    st.any List.isEmpty = false := by
  rcases st with _ | (_ | ⟨_, _⟩) <;> first | rfl | contradiction

private theorem rv_verdict_facts (k : PackageKind) (loc : Option Located) (v : Verdict) (fs : Facts) :
    let c := verdictReport k loc v fs
    c.transactionHash = some fs.txHash ∧ c.blockNumber = some fs.number ∧
      c.blockHash = some fs.blockHash ∧ c.provisionalTime = fs.provisional ∧ c.status ≠ .valid := by
  unfold verdictReport
  repeat' split
  all_goals simp [withFacts]

private theorem rv_fresh_result {e : Evidence} {inc : Inclusion} {st : Option (List StatedTime)}
    {loc : Option Located} {env : FreshEnv} {fs : Facts} {ps : List Question} {k : Nat}
    {ans : List Answer} {doc : Option Document} {r : Report} {qs : List Question} {w : Nat}
    (h : freshStage e inc st loc env fs ps k ans doc = .done r qs w) :
    (∃ v, r.chain = verdictReport e.kind loc v fs) ∨
    (∃ blk, validReport e inc st blk fs = some r.chain) := by
  unfold freshStage at h
  split at h <;> try contradiction
  · cases h
    exact .inl ⟨_,rfl⟩
  · split at h <;> try contradiction
    rename_i c hc
    cases h
    exact .inr ⟨_,hc⟩

private theorem rv_valid_facts {e : Evidence} {inc : Inclusion} {st : Option (List StatedTime)}
    {blk : Block} {fs : Facts} {c : ChainReport} (h : validReport e inc st blk fs = some c) :
    c.transactionHash = some fs.txHash ∧ c.blockNumber = some fs.number ∧
      c.blockHash = some fs.blockHash ∧ (c.status = .valid → c.provisionalTime = none) ∧
      (c.status ≠ .valid → c.provisionalTime = fs.provisional) := by
  unfold validReport at h
  dsimp only at h
  repeat' split at h
  all_goals cases h
  all_goals simp [withFacts]

/-- **X20** (the facts of early evidence). For early evidence that reaches the chain check, a
result that states a transaction states either the file's facts (its hash, block number and block
hash, no provisional time: the run stopped before locate found anything) or the facts of what
locate found on the answers after the identity questions, with the located block's time as the
provisional time unless the result is `valid`, when the provisional time is cleared and the
recorded time is the fresh block's -/
theorem X20 {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {t : SignedTx} {inc : Inclusion}
    {cid n i : Nat} {raw s20 pl : List UInt8} {others : List (List UInt8)} {r : Report}
    {qs : List Question} {w : Nat} {th : List UInt8}
    (hk : e.kind = .evidenceBeforeFinality) (hp : Prepared e st t inc cid raw n i)
    (hs : senderBytes t = some s20) (hpl : payload e.commitment = .ok pl)
    (ho : optAll (e.otherAttempts.map hexBytes) = some others)
    (h : verifyRun e doc st back ahead now ans = .done r qs w) (hth : r.chain.transactionHash = some th) :
    (th = t.hash ∧ r.chain.blockNumber = some n ∧ r.chain.blockHash = some inc.blockHash ∧
      r.chain.provisionalTime = none ∧ r.chain.status ≠ .valid) ∨
    (∃ qs₀ w₀ l qsL wL, identityRun cid e.network.genesisHash ans = .done .pass qs₀ w₀ ∧
      locateRun (locEnv t cid s20 pl raw others n back ahead) (ans.drop qs₀.length) = .done (.found l) qsL wL ∧
      th = l.txHash ∧ r.chain.blockNumber = some l.number ∧ r.chain.blockHash = some l.blockHash ∧
      (r.chain.status = .valid → r.chain.provisionalTime = none) ∧
      (r.chain.status ≠ .valid → r.chain.provisionalTime = some (l.time * 1000000))) := by
  obtain ⟨ht,hi,hm,hst,hc,hr,hn,hj⟩ := hp
  let fs : Facts := ⟨cid,t.hash,n,inc.blockHash,now,none⟩
  have original (s f why) (heq : r.chain = withFacts s f why fs) (hne : s ≠ .valid) :
      th = t.hash ∧ r.chain.blockNumber = some n ∧ r.chain.blockHash = some inc.blockHash ∧
        r.chain.provisionalTime = none ∧ r.chain.status ≠ .valid := by
    rw [heq] at hth ⊢
    exact ⟨(Option.some.inj hth).symm,rfl,rfl,rfl,hne⟩
  simp only [machine_verify, verifyOf, ht, hi, rv_matches hm, rv_starts hst,
    Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, hc, hr, hn, hj, hs, hpl, hk, ho] at h
  split at h <;> try contradiction
  · left
    exact original .unavailable _ _ (congrArg Report.chain (SubRun.done.inj h).1.symm) (by decide)
  · left
    exact original .unavailable _ _ (congrArg Report.chain (SubRun.done.inj h).1.symm) (by decide)
  rename_i qs₀ w₀ hid
  split at h
  · left
    exact original .invalid _ _ (congrArg Report.chain (SubRun.done.inj h).1.symm) (by decide)
  split at h <;> try contradiction
  · rename_i v _ _ _
    left
    cases h
    obtain ⟨hh,hnum,hbh,hp',hne⟩ := rv_verdict_facts .evidenceBeforeFinality none v fs
    exact ⟨Option.some.inj (hth.symm.trans hh),hnum,hbh,hp',hne⟩
  · rename_i l qsL wL hl
    right
    refine ⟨qs₀,w₀,l,qsL,wL,hid,hl,?_⟩
    rcases rv_fresh_result h with ⟨v,hv⟩ | ⟨blk,hb⟩
    · rw [hv] at hth ⊢
      obtain ⟨hh,hnum,hbh,hp',hne⟩ := rv_verdict_facts e.kind (some l) v
        ⟨cid,l.txHash,l.number,l.blockHash,now,some (l.time * 1000000)⟩
      exact ⟨Option.some.inj (hth.symm.trans hh),hnum,hbh,fun hs' => (hne hs').elim,fun _ => hp'⟩
    · obtain ⟨hh,hnum,hbh,hv,hnv⟩ := rv_valid_facts hb
      exact ⟨Option.some.inj (hth.symm.trans hh),hnum,hbh,hv,hnv⟩

/-- **X20** (the note). Unless the Python raises after printing, stderr ends with the note of
independent.py:187-191 (`note`) and a newline. X31_stderr below also specifies the sentence before it. -/
theorem X20_note (e : Evidence) (r : Report) (hn : Ending.printsThenRefuses e r = false) :
    ∃ s, (render (.result e r)).stderr = s ++ note e r ++ [0x0A] := by
  refine ⟨Render.sentence e (outcome r.toResult) r, ?_⟩
  simp only [render, BProof.note_eq]

private theorem rv_aware (t : Moment) (starts : List StatedTime) (h : anyStartBy t starts = some true) :
    ∃ us, StatedTime.aware us ∈ starts ∧ us ≤ (t : Int) := by
  induction starts with
  | nil => simp [anyStartBy] at h
  | cons s starts ih =>
    cases s with
    | naive => contradiction
    | aware u =>
      rw [anyStartBy] at h
      split at h
      · exact ⟨u, by simp, by assumption⟩
      · obtain ⟨a,ha,hle⟩ := ih h
        exact ⟨a,List.mem_cons_of_mem _ ha,hle⟩

private theorem rv_valid_start {e : Evidence} {inc : Inclusion} {starts : List StatedTime}
    {blk : Block} {fs : Facts} {c : ChainReport}
    (h : validReport e inc (some starts) blk fs = some c) (hv : c.status = .valid) :
    ∃ us ts, StatedTime.aware us ∈ starts ∧ c.recordedTime = some ts ∧ us ≤ (ts : Int) := by
  unfold validReport at h
  dsimp only at h
  split at h
  · cases h; contradiction
  split at h <;> try contradiction
  · cases h; contradiction
  · rename_i ht
    obtain ⟨us,hu,hle⟩ := rv_aware _ _ ht
    cases h
    exact ⟨us,_,hu,rfl,hle⟩

/-- **X21** (a signer history and `valid`). With a signer history, a `valid` result means one of
the sender's start times on this network is an instant at or before the block's time (the
recorded time) -/
theorem X21_valid {e : Evidence} {doc : Option Document} {starts : List StatedTime}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {r : Report} {qs : List Question} {w : Nat}
    (h : verifyRun e doc (some starts) back ahead now ans = .done r qs w) (hv : r.chain.status = .valid) :
    ∃ us ts, StatedTime.aware us ∈ starts ∧ r.chain.recordedTime = some ts ∧ us ≤ (ts : Int) := by
  have fresh (inc loc env fs ps k)
      (hr : freshStage e inc (some starts) loc env fs ps k ans doc = .done r qs w) :
      ∃ us ts, StatedTime.aware us ∈ starts ∧ r.chain.recordedTime = some ts ∧ us ≤ (ts : Int) := by
    rcases rv_fresh_result hr with ⟨v,he⟩ | ⟨blk,hb⟩
    · rw [he] at hv
      exact ((rv_verdict_facts e.kind loc v fs).2.2.2.2 hv).elim
    · exact rv_valid_start hb hv
  rw [machine_verify] at h
  unfold verifyOf at h
  split at h
  · split at h
    · cases h; contradiction
    split at h
    · cases h; contradiction
    split at h <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    · cases h; contradiction
    · cases h; contradiction
    split at h
    · split at h
      · cases h; contradiction
      split at h <;> try contradiction
      split at h <;> try contradiction
      · rename_i v ps k _
        cases h
        exact ((rv_verdict_facts e.kind none v _).2.2.2.2 hv).elim
      · exact fresh _ _ _ _ _ _ h
    · exact fresh _ _ _ _ _ _ h
  · cases h; contradiction

/-- **X21** (a history that does not list the sender). With a transaction and an inclusion, a
matching commitment, and a signer history that lists no start for the sender on this network
(another or no `network.chainId`, an empty or missing `signers`, `{}` or `""` as the collection),
the result is `invalid`, `sender_not_in_signer_history`, with no question. Source:
independent.py:89-95; spec section 4b, "Not crashes". -/
theorem X21_empty {e : Evidence} {doc : Option Document} {back ahead : Nat} {now : Moment}
    {ans : List Answer} {t : SignedTx} {inc : Inclusion}
    (ht : e.transaction = some t) (hi : e.inclusion = some inc) (hm : Matches e) :
    ∃ r, verifyRun e doc (some []) back ahead now ans = .done r [] 0 ∧
      r.chain.status = .invalid ∧ r.chain.reason = some .senderNotInSignerHistory := by
  rw [machine_verify]
  simp only [verifyOf, ht, hi, rv_matches hm, Bool.true_eq_false, ↓reduceIte]
  exact ⟨_, rfl, rfl, rfl⟩

/-! # The bridge between the run and verify (group P3) -/

private theorem rv_done (i : Inputs) (u : List UInt8) (e : Evidence)
    (m : Move VerifyState Report) (ans : List Answer) (acc qs : List Question)
    (r : Report) (w : Nat)
    (h : drive verifyStep VerifyState.work m ans acc = .done r qs w) :
    let p := verifyMove i u e m
    ∃ rest : List Question, qs = acc.reverse ++ rest ∧
      (∀ q v, m = .ask q v → rest ≠ []) ∧
      runFrom p.1 p.2 (ans.map .answer) = some (resultEnding e r) ∧
      traceFrom p.1 p.2 (ans.map .answer) =
        (rest.zip ans).map (fun qa => (.ask u qa.1, .answer qa.2)) := by
  induction ans generalizing m acc with
  | nil =>
    cases m <;> simp [drive] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨[], by simp, by simp, rfl, rfl⟩
  | cons a ans ih =>
    cases m with
    | refused => simp [drive] at h
    | done =>
      simp [drive] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨[], by simp, by simp, rfl, rfl⟩
    | ask q v =>
      rw [drive] at h
      obtain ⟨rest,hr,_,hend,htr⟩ := ih _ _ h
      refine ⟨q :: rest, by simp [hr], by simp, ?_, ?_⟩
      · simpa only [List.map_cons, verifyMove, runFrom, step] using hend
      · simpa only [List.map_cons, verifyMove, cli_trace_cons, step, List.zip_cons_cons,
          List.cons.injEq, true_and] using htr

private theorem rv_ending {i : Inputs} {a : Args} {evs : List Event} {acts : List (Action × Event)}
    {j : JsonDoc} {doc : Option Document} {sj : Option JsonDoc} {e : Evidence}
    {st : Option (List StatedTime)} {ans : List Answer} {r : Report} {qs : List Question} {w : Nat}
    (hargs : parseArgs i.argv = .args a) (hf : FilesOk a evs acts j doc sj)
    (hev : validateEvidence j = .ok e) (hst : StartsOk e sj st)
    (hurl : qs ≠ [] → rpcClass a.rpc = .ask)
    (hv : verifyRun e doc st a.back a.ahead i.now ans = .done r qs w) :
    run i (evs ++ ans.map .answer) = some (resultEnding e r) ∧
    trace i (evs ++ ans.map .answer) = acts ++ (qs.zip ans).map (fun qa => (.ask a.rpc qa.1, .answer qa.2)) := by
  obtain ⟨hr,ht⟩ := cli_files hargs hf (ans.map .answer)
  unfold verifyRun at hv
  obtain ⟨rest,hqs,hn,he,ht'⟩ := rv_done i a.rpc e _ _ _ _ _ _ hv
  simp only [List.reverse_nil, List.nil_append] at hqs
  subst rest
  have hm : validateThen i a j doc sj =
      verifyMove i a.rpc e (verifyStart e doc st a.back a.ahead i.now) := by
    have hstart : beginVerify i a e doc st =
        verifyMove i a.rpc e (verifyStart e doc st a.back a.ahead i.now) := by
      unfold beginVerify
      cases h : verifyStart e doc st a.back a.ahead i.now with
      | ask q v => simp only [hurl (hn q v h), verifyMove]
      | _ => rfl
    rw [← hstart]
    unfold validateThen
    rw [hev]
    cases sj <;> cases hx : e.transaction <;> simp [StartsOk, hx] at hst ⊢ <;> rw [hst]
  rw [hm] at hr ht
  exact ⟨hr.trans he, ht.trans (congrArg (acts ++ ·) ht')⟩

/-- **run_render.** When the arguments parse, every file reads and scans, the evidence validates,
the signer history reads, and verify ends with a result: the run ends with that result for that
evidence, after reading the files and asking exactly verify's questions at the `--rpc` value (which
must be admitted when there is a question). -/
theorem run_render {i : Inputs} {a : Args} {evs : List Event} {acts : List (Action × Event)}
    {j : JsonDoc} {doc : Option Document} {sj : Option JsonDoc} {e : Evidence}
    {st : Option (List StatedTime)} {ans : List Answer} {r : Report} {qs : List Question} {w : Nat}
    (hargs : parseArgs i.argv = .args a) (hf : FilesOk a evs acts j doc sj)
    (hev : validateEvidence j = .ok e) (hst : StartsOk e sj st)
    (hurl : qs ≠ [] → rpcClass a.rpc = .ask)
    (hv : verifyRun e doc st a.back a.ahead i.now ans = .done r qs w)
    (hpr : Ending.printsThenRefuses e r = false) :
    run i (evs ++ ans.map .answer) = some (.result e r) ∧
    trace i (evs ++ ans.map .answer) = acts ++ (qs.zip ans).map (fun qa => (.ask a.rpc qa.1, .answer qa.2)) := by
  simpa [resultEnding, hpr] using rv_ending hargs hf hev hst hurl hv

theorem run_blockNumberKey {i : Inputs} {a : Args} {evs : List Event} {acts : List (Action × Event)}
    {j : JsonDoc} {doc : Option Document} {sj : Option JsonDoc} {e : Evidence}
    {st : Option (List StatedTime)} {ans : List Answer} {r : Report} {qs : List Question} {w : Nat}
    (hargs : parseArgs i.argv = .args a) (hf : FilesOk a evs acts j doc sj)
    (hev : validateEvidence j = .ok e) (hst : StartsOk e sj st)
    (hurl : qs ≠ [] → rpcClass a.rpc = .ask)
    (hv : verifyRun e doc st a.back a.ahead i.now ans = .done r qs w)
    (hpr : Ending.printsThenRefuses e r = true) :
    run i (evs ++ ans.map .answer) = some (.refused .blockNumberKey) ∧
    trace i (evs ++ ans.map .answer) = acts ++ (qs.zip ans).map (fun qa => (.ask a.rpc qa.1, .answer qa.2)) := by
  simpa [resultEnding, hpr] using rv_ending hargs hf hev hst hurl hv

private theorem rv_move_result (i : Inputs) (u : List UInt8) (e : Evidence)
    (m : Move VerifyState Report) (es : List Event) (acc : List Question)
    {e' : Evidence} {r : Report}
    (h : runFrom (verifyMove i u e m).1 (verifyMove i u e m).2 es = some (.result e' r)) :
    e' = e ∧ ∃ qs w, drive verifyStep VerifyState.work m
      (es.map (fun ev => match ev with | .answer a => a | _ => .unreachable)) acc = .done r qs w := by
  induction es generalizing m acc with
  | nil =>
    cases m <;> simp [verifyMove, finishWith, runFrom, resultEnding] at h
    split at h <;> cases h
    exact ⟨rfl,_,_,rfl⟩
  | cons ev es ih =>
    cases m with
    | refused => simp [verifyMove, finishWith, runFrom] at h
    | done =>
      simp only [verifyMove, finishWith, runFrom, resultEnding] at h
      split at h <;> cases h
      exact ⟨rfl,_,_,rfl⟩
    | ask q v =>
      simp only [verifyMove, runFrom, step] at h
      simp only [List.map_cons, drive]
      exact ih _ (q :: acc) h

private theorem rv_begin_result (i : Inputs) (a : Args) (e : Evidence)
    (doc : Option Document) (st : Option (List StatedTime)) (es : List Event)
    {e' : Evidence} {r : Report}
    (h : runFrom (beginVerify i a e doc st).1 (beginVerify i a e doc st).2 es = some (.result e' r)) :
    e' = e ∧ ∃ ans qs w, verifyRun e' doc st a.back a.ahead i.now ans = .done r qs w := by
  unfold beginVerify at h
  unfold verifyRun
  cases hm : verifyStart e doc st a.back a.ahead i.now <;> rw [hm] at h
  · rename_i q v
    dsimp only at h
    cases hc : rpcClass a.rpc <;> rw [hc] at h
    case refuse => simp [finishWith, runFrom] at h
    case ask =>
      obtain ⟨rfl,qs,w,hd⟩ := rv_move_result i a.rpc e (.ask q v) es [] h
      rw [hm]
      exact ⟨rfl,_,qs,w,hd⟩
    case unreachable =>
      dsimp only at h
      cases hs : verifyStep v .unreachable <;> simp [hs, finishWith, runFrom] at h
      unfold resultEnding at h
      split at h <;> cases h
      rw [hm]
      exact ⟨rfl,[.unreachable], by simp [drive, hs]⟩
  · simp only [finishWith, runFrom, resultEnding] at h
    split at h <;> cases h
    rw [hm]
    exact ⟨rfl,[],_,_,rfl⟩
  · simp [finishWith, runFrom] at h

/-- **run_result_of.** A result that the run ends with is verify's result for the evidence it
names, on some document, signer history, window and answers, at the run's `now`. Source:
independent.py:176-184. -/
theorem run_result_of {i : Inputs} {evs : List Event} {e : Evidence} {r : Report}
    (h : run i evs = some (.result e r)) :
    ∃ doc st back ahead ans qs w, verifyRun e doc st back ahead i.now ans = .done r qs w := by
  let yields (p : State × Action) := ∀ es, runFrom p.1 p.2 es = some (.result e r) →
    ∃ doc st back ahead ans qs w, verifyRun e doc st back ahead i.now ans = .done r qs w
  have refused (why : Refusal) : yields (finishWith i (.refused why)) := by
    simp [yields, finishWith, runFrom]
  have file (s : State) (act : Action) (ha : (∃ p, act = .readFile p) ∨ (∃ p, act = .hashFile p))
      (next : ∀ ev, yields (step s ev)) : yields (s,act) := by
    intro es
    rcases ha with ⟨p,rfl⟩ | ⟨p,rfl⟩ <;> cases es with
    | nil => intro he; contradiction
    | cons ev es => exact next ev es
  have beginV (a ev doc st) : yields (beginVerify i a ev doc st) := by
    intro es he
    exact ⟨doc,st,a.back,a.ahead,(rv_begin_result i a ev doc st es he).2⟩
  have val (a j doc sj) : yields (validateThen i a j doc sj) := by
    unfold validateThen
    split
    · simp [yields, finishWith, runFrom]
    split
    · split
      · exact refused _
      · exact beginV _ _ _ _
    · exact beginV _ _ _ _
  have docStep (a j doc) : yields (afterDocument i a j doc) := by
    unfold afterDocument
    split
    · split
      · simp [yields, finishWith, runFrom]
      apply file _ _ (.inl ⟨_,rfl⟩)
      intro ev
      simp only [step]
      repeat' first | exact val _ _ _ _ | exact refused _ | split | simp [yields, finishWith, runFrom]
    · exact val _ _ _ _
  have evidence (a j) : yields (afterEvidence i a j) := by
    simp only [afterEvidence]
    split
    · apply file _ _ (.inr ⟨_,rfl⟩)
      intro ev
      simp only [step]
      split
      · exact docStep _ _ _
      · exact refused _
    · repeat' first | exact docStep _ _ _ | exact refused _ | split
  have initial : yields (start i) := by
    unfold start
    split
    · simp [yields, finishWith, runFrom]
    · simp [yields, finishWith, runFrom]
    apply file _ _ (.inl ⟨_,rfl⟩)
    intro ev
    simp only [step]
    repeat' first | exact evidence _ _ | exact refused _ | split
  exact initial evs h

/-- **run_evidenceFile.** The evidence file cannot be read, or is no JSON text of the strict
subset: the run is refused there (the Python raises at independent.py:163-164). -/
theorem run_evidenceFile {i : Inputs} {a : Args} {fr : FileRead} {evs : List Event}
    (hargs : parseArgs i.argv = .args a)
    (hfr : fr = .failed ∨ ∃ b, fr = .bytes b ∧ scanJson .file b = none) :
    run i (.file fr :: evs) = some (.refused .evidenceFile) := by
  rcases hfr with rfl | ⟨b,rfl,hb⟩
  · simp [run, start, hargs, runFrom, step, finishWith]
  · simp [run, start, hargs, runFrom, step, hb, finishWith]

/-- **refused_conversions** (spec section 4b rows 1 and 6). When verify gets past the three early
returns of independent.py:90-95 (a transaction and an inclusion, a matching commitment, a signer
history absent or listing the sender), it converts in the order of :97-99, before any question: a
chain id of more than 4300 digits is refused (`integerDigits`); then a `raw` with an odd number of
digits (`transactionRaw`); then a block number or an index of more than 4300 digits
(`integerDigits`). -/
theorem refused_conversions {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {t : SignedTx} {inc : Inclusion}
    (ht : e.transaction = some t) (hi : e.inclusion = some inc) (hm : Matches e) (hst : st ≠ some []) :
    (pyInt e.network.chainId = none →
      verifyRun e doc st back ahead now ans = .refused .integerDigits [] 0) ∧
    ((pyInt e.network.chainId).isSome = true → hexBytes t.raw = none →
      verifyRun e doc st back ahead now ans = .refused .transactionRaw [] 0) ∧
    ((pyInt e.network.chainId).isSome = true → (hexBytes t.raw).isSome = true →
      (pyInt inc.blockNumber = none ∨ pyInt inc.transactionIndex = none) →
      verifyRun e doc st back ahead now ans = .refused .integerDigits [] 0) := by
  simp only [machine_verify, verifyOf, ht, hi, rv_matches hm, rv_starts hst,
    Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_,?_,?_⟩
  · intro hc
    rw [hc]
  · intro hc hr
    obtain ⟨cid,hcid⟩ := Option.isSome_iff_exists.mp hc
    rw [hcid, hr]
  · intro hc hr hbad
    obtain ⟨cid,hcid⟩ := Option.isSome_iff_exists.mp hc
    obtain ⟨raw,hraw⟩ := Option.isSome_iff_exists.mp hr
    rw [hcid, hraw]
    rcases hbad with hn | hj
    · rw [hn]
    · rw [hj]
      cases pyInt inc.blockNumber <;> rfl

private theorem rv_attempts (os : List (List UInt8)) (h : ∀ o ∈ os, (hexBytes o).isSome = true) :
    ∃ others, optAll (os.map hexBytes) = some others := by
  induction os with
  | nil => exact ⟨[],rfl⟩
  | cons o os ih =>
    obtain ⟨bs,hbs⟩ := Option.isSome_iff_exists.mp (h o (by simp))
    obtain ⟨rest,hr⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨bs :: rest, by simp [optAll, hbs, hr]⟩

/-- **refused_chainIdZero** (spec section 4b row 5). Where X5 would apply but the local check of
the file's transaction refuses with no reason (a chain id of 0: `TxIntent` raises a plain
`ValueError`, which nothing catches), the run is refused after the identity questions. Source:
ethereum.py:61, 158; checks.py:31; independent.py:104-110. -/
theorem refused_chainIdZero {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {t : SignedTx} {inc : Inclusion}
    {cid n i : Nat} {raw s20 pl : List UInt8} {qs₀ : List Question} {w₀ : Nat}
    (hp : Prepared e st t inc cid raw n i) (hs : senderBytes t = some s20)
    (hpl : payload e.commitment = .ok pl)
    (hid : identityRun cid e.network.genesisHash ans = .done .pass qs₀ w₀)
    (hgate : e.kind = .evidenceBeforeFinality → Keccak.keccak256 raw = t.hash)
    (hothers : e.kind = .evidenceBeforeFinality → ∀ o ∈ e.otherAttempts, (hexBytes o).isSome = true)
    (hchk : Transaction.check raw cid s20 (some pl) = .error .noReason) :
    verifyRun e doc st back ahead now ans = .refused .chainIdZero qs₀ 1 := by
  obtain ⟨ht,hi,hm,hst,hc,hr,hn,hj⟩ := hp
  have hz := identity_zero cid e.network.genesisHash ans
  rw [← identity_spec, hid] at hz
  change w₀ = 0 at hz
  simp only [machine_verify, verifyOf, ht, hi, rv_matches hm, rv_starts hst,
    Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, hc, hr, hn, hj, hs, hpl, hid, hz]
  by_cases hk : e.kind = .evidenceBeforeFinality
  · obtain ⟨others,ho⟩ := rv_attempts _ (hothers hk)
    simp [hk, hgate hk, ho, locateRun, locateStart, recover, locEnv, hchk, drive]
  · simp [hk, freshStage, fresh_spec, freshOf, freshEnvOf, hchk]

private theorem rv_naive (t : Moment) (pre post : List StatedTime) (us : Int)
    (hpre : ∀ s ∈ pre, ∃ a, s = .aware a ∧ (t : Int) < a) :
    anyStartBy t (pre ++ .naive us :: post) = none := by
  induction pre with
  | nil => rfl
  | cons s pre ih =>
    obtain ⟨a,rfl,ha⟩ := hpre s (by simp)
    simp only [List.cons_append, anyStartBy, ite_eq_right (Int.not_le.mpr ha)]
    exact ih (fun x hx => hpre x (List.mem_cons_of_mem _ hx))

/-- **refused_naiveActiveFrom** (spec section 4b row 11). Evidence other than early: verify's
identity check passed, fresh_check, held to the file's block, passed with
`blk`, final evidence states `blk`'s time, and in the sender's starts a time without offset comes
before any aware start at or before `blk`'s time: the run is refused after all the questions (`TypeError`,
independent.py:119). -/
theorem refused_naiveActiveFrom {e : Evidence} {doc : Option Document} {starts : List StatedTime}
    {back ahead : Nat} {now : Moment} {ans : List Answer}
    {w₀ w₁ cid n i : Nat} {t : SignedTx} {inc : Inclusion} {raw s20 pl : List UInt8} {blk : Block}
    {qs₀ qs₁ : List Question} {pre post : List StatedTime} {us : Int}
    (hk : e.kind ≠ .evidenceBeforeFinality)
    (hp : Prepared e (some starts) t inc cid raw n i) (hs : senderBytes t = some s20)
    (hpl : payload e.commitment = .ok pl)
    (hid : identityRun cid e.network.genesisHash ans = .done .pass qs₀ w₀)
    (hf : freshCheckRun (freshEnvOf e cid s20 pl raw t.hash n inc.blockHash i) (ans.drop qs₀.length) =
      .done (.valid blk) qs₁ w₁)
    (htime : e.kind = .evidence → isAwareAt inc.blockTime (blk.timestamp * 1000000 : Nat) = true)
    (hsplit : starts = pre ++ StatedTime.naive us :: post)
    (hpre : ∀ s ∈ pre, ∃ a, s = .aware a ∧ (blk.timestamp * 1000000 : Nat) < a) :
    verifyRun e doc (some starts) back ahead now ans = .refused .naiveActiveFrom (qs₀ ++ qs₁) (w₀ + w₁) := by
  obtain ⟨ht,hi,hm,hst,hc,hr,hn,hj⟩ := hp
  have htime' : ¬(e.kind = .evidence ∧
      isAwareAt inc.blockTime (blk.timestamp * 1000000 : Nat) = false) := by
    rintro ⟨he,hf'⟩
    rw [htime he] at hf'
    contradiction
  have hnaive : anyStartBy (blk.timestamp * 1000000) starts = none := by
    rw [hsplit]
    exact rv_naive _ _ _ _ hpre
  simp only [machine_verify, verifyOf, ht, hi, rv_matches hm, rv_starts hst,
    Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, hc, hr, hn, hj, hs, hpl, hid, hk,
    freshStage, hf, validReport, htime', hnaive]

/-- **run_signers** (spec section 4b rows 7-10). When the arguments parse, every file reads and
scans and the evidence validates with a transaction, a signer history that `_signer_starts`
cannot read ends the run there, before any question, whatever the commitment: the shape refusals
of `signerStarts`. -/
theorem run_signers {i : Inputs} {a : Args} {evs : List Event} {acts : List (Action × Event)}
    {j js : JsonDoc} {doc : Option Document} {e : Evidence} {t : SignedTx} {why : Refusal}
    (hargs : parseArgs i.argv = .args a) (hf : FilesOk a evs acts j doc (some js))
    (hev : validateEvidence j = .ok e) (ht : e.transaction = some t)
    (hs : signerStarts js e.network.chainId t.sender = .error why) :
    run i evs = some (.refused why) ∧ trace i evs = acts := by
  simpa [validateThen, hev, ht, hs, finishWith, runFrom, traceFrom, traceAcc] using cli_files hargs hf []

/-- **refused_files** (spec section 4b rows 13-16). After the evidence reads and scans, the
`--pdf` file that cannot be read is refused (`pdfFile`); a non-empty `--sha256` that is not
hexadecimal as `bytes.fromhex` reads it after strip and lower case is refused (`sha256Text`); a
`--signers` file that cannot be read or does not scan is refused (`signersFile`); each before the
evidence is validated and before any question. -/
theorem refused_files {i : Inputs} {a : Args} {b : ByteArray} {j : JsonDoc}
    (hargs : parseArgs i.argv = .args a) (hscan : scanJson .file b = some j) :
    (∀ p evs, a.pdf = some p → p ≠ [] →
      run i (.file (.bytes b) :: .digest .failed :: evs) = some (.refused .pdfFile)) ∧
    (∀ s evs, (a.pdf = none ∨ a.pdf = some []) → a.sha256 = some s → s ≠ [] → digestOfText s = none →
      run i (.file (.bytes b) :: evs) = some (.refused .sha256Text)) ∧
    (∀ p evs, (a.pdf = none ∨ a.pdf = some []) → (a.sha256 = none ∨ a.sha256 = some []) →
      a.signers = some p → p ≠ [] →
      (run i (.file (.bytes b) :: .file .failed :: evs) = some (.refused .signersFile) ∧
       ∀ bs, scanJson .file bs = none →
        run i (.file (.bytes b) :: .file (.bytes bs) :: evs) = some (.refused .signersFile))) := by
  refine ⟨?_,?_,?_⟩
  · intro p evs hp hn
    simp [run, start, hargs, runFrom, step, hscan, afterEvidence, hp, finishWith]
  · intro s evs hp hs hn hd
    have hp := hp.resolve_right (A7_nonempty hargs).1
    simp [run, start, hargs, runFrom, step, hscan, afterEvidence, hp, hs, hd, finishWith]
  · intro p evs hp hs hg hn
    have hp := hp.resolve_right (A7_nonempty hargs).1
    have hs := hs.resolve_right (A7_nonempty hargs).2
    simp [run, start, hargs, runFrom, step, hscan, afterEvidence, hp, hs, afterDocument, hg, hn,
        finishWith] <;> intro bs hb <;> simp [hb, runFrom]

namespace Spec

/-- A well-formed question: a nonce question's sender is `0x` and 40 hexadecimal digits of either
case (protocol.py:27), so its JSON needs no escape and `body` is what httpx sends. -/
def QuestionOk : Question → Bool
  | .nonce s =>
    match s with
    | 0x30 :: 0x78 :: cs => cs.length == 40 && cs.all (fun b => isHexLower (lowerC b.toNat))
    | _ => false
  | _ => true

/-- The hash a receipt question asks for. -/
def receiptHash : Question → Option (List UInt8)
  | .receipt h => some h
  | _ => none

/-- locate's candidates (checks.py:103-113): from `cs` (the first check's transaction first), the
other attempts `os` (already `others[:2 * SIBLINGS]`) checked in order while at most `siblings`
were added, each of the first check's `nonce` and of a hash not yet listed appended; `w` counts
the checks. `.error w` where a check raises a plain `ValueError` (a chain id of 0: not caught,
the run is refused). -/
def candidatesLoop (env : LocateEnv) (nonce : Nat) : List (List UInt8) → List Transaction.Checked → Nat →
    Except Nat (List Transaction.Checked × Nat)
  | [], cs, w => .ok (cs, w)
  | o :: os, cs, w =>
    if siblings < cs.length then .ok (cs, w)
    else
      match Transaction.check o env.chainId env.sender20 (some env.expected) with
      | .error .noReason => .error (w + 1)
      | .error (.reason _) => candidatesLoop env nonce os cs (w + 1)
      | .ok t =>
        if t.intent.nonce = nonce ∧ cs.all (fun c => c.hash != t.hash) = true then
          candidatesLoop env nonce os (cs ++ [t]) (w + 1)
        else candidatesLoop env nonce os cs (w + 1)

/-- The first listed transaction of a full block that locate stops at (checks.py:139-141): the
sender's, at a nonce not below the first check's `nonce`. -/
def firstRelevant (env : LocateEnv) (nonce : Nat) (b : FullBlock) : Option (Nat × Listed) :=
  ((b.transactions.filterMap readListed).zipIdx.find? (fun p => p.1.sender == env.sender.map lowerB && nonce ≤ p.1.nonce)).map
    (fun p => (p.2, p.1))

/-- The comma-separated values in a Content-Length field, removing the optional
space and tab around each. The prefix is accumulated in forward order. -/
def lengthValues : List UInt8 → List UInt8 → List (List UInt8)
  | [], soFar => [CurlArgs.trimBlanks soFar]
  | c :: cs, soFar =>
    if c = 44 then CurlArgs.trimBlanks soFar :: lengthValues cs []
    else lengthValues cs (soFar ++ [c])

def validLength (x : List UInt8) : Prop :=
  x ≠ [] ∧ x.length ≤ 20 ∧ ∀ b ∈ x, 48 ≤ b ∧ b ≤ 57

def transferCodings (hs : List (List UInt8 × List UInt8)) : List (List UInt8) :=
  hs.filterMap fun h =>
    if h.1.map Rpc.lowerB = bytesOf "transfer-encoding" then some (h.2.map Rpc.lowerB) else none

/-- Supply a file by its first entry and use the next recorded response
only for a question. Reproduce the event stream in forward order. -/
def scriptEvents (files : List (List UInt8 × ByteArray)) (seen : ProviderView.View) :
    Nat → State × Action → List (Nat × ByteArray) → List Event
  | 0, _, _ | _, (_, .finish _), _ | _, (_, .ask _ _), [] => []
  | n + 1, (s, .readFile p), answers =>
    let ev := Event.file (match files.find? (fun f => f.1 == p) with
      | some (_, b) => .bytes b
      | none => .failed)
    ev :: scriptEvents files seen n (step s ev) answers
  | n + 1, (s, .hashFile p), answers =>
    let ev := Event.digest (match files.find? (fun f => f.1 == p) with
      | some (_, b) => .digest (sha256 b.toList)
      | none => .failed)
    ev :: scriptEvents files seen n (step s ev) answers
  | n + 1, (s, .ask _ q), (code, bytes) :: answers =>
    let checked := ProviderView.checkSiblings seen s q (httpAnswer (CurlArgs.replyOf code bytes))
    let ev := Event.answer checked.2
    ev :: scriptEvents files checked.1 n (step s ev) answers

end Spec

open Spec

/-- Put `pre` before the first part (the parts of `Spec.splitOn` are never none). -/
def consFirst (pre : List UInt8) : List (List UInt8) → List (List UInt8)
  | p :: ps => (pre ++ p) :: ps
  | [] => [pre]

private theorem spec_splitOn_cons (sep b : UInt8) (rest : List UInt8) :
    Spec.splitOn sep (b :: rest) =
      if b = sep then [] :: Spec.splitOn sep rest else consFirst [b] (Spec.splitOn sep rest) := by
  simp only [Spec.splitOn, List.foldr_cons]
  split
  · rfl
  · cases List.foldr _ [[]] rest <;> simp [consFirst]

private theorem spec_splitOn_ne_nil (sep : UInt8) (h : List UInt8) : Spec.splitOn sep h ≠ [] := by
  cases h with
  | nil => simp [Spec.splitOn]
  | cons b rest =>
    rw [spec_splitOn_cons]
    split
    · simp
    · cases Spec.splitOn sep rest <;> simp [consFirst]

private theorem consFirst_nil (x : List (List UInt8)) (hx : x ≠ []) : consFirst [] x = x := by
  cases x with
  | nil => exact absurd rfl hx
  | cons p ps => simp [consFirst]

private theorem consFirst_append (a b : List UInt8) (x : List (List UInt8)) :
    consFirst a (consFirst b x) = consFirst (a ++ b) x := by
  cases x <;> simp [consFirst]

private theorem rpc_splitLoop (sep : UInt8) (h cur : List UInt8) (acc : List (List UInt8)) :
    Rpc.splitLoop sep h cur acc = acc.reverse ++ consFirst cur.reverse (Spec.splitOn sep h) := by
  induction h generalizing cur acc with
  | nil => simp [Rpc.splitLoop, Spec.splitOn, consFirst]
  | cons b rest ih =>
    rw [spec_splitOn_cons]
    by_cases hb : b = sep
    · simp only [Rpc.splitLoop, hb, ite_true, ih, List.reverse_nil]
      rw [consFirst_nil _ (spec_splitOn_ne_nil sep rest)]
      simp [consFirst]
    · simp only [Rpc.splitLoop, hb, ite_false, ih, consFirst_append]
      simp

private theorem rpc_splitOn (sep : UInt8) (h : List UInt8) : Rpc.splitOn sep h = Spec.splitOn sep h := by
  simp only [Rpc.splitOn, rpc_splitLoop, List.reverse_nil, List.nil_append]
  exact consFirst_nil _ (spec_splitOn_ne_nil sep h)

private theorem rpc_takeWhileLoop (p : UInt8 → Bool) (acc xs : List UInt8) :
    Rpc.takeWhileLoop p acc xs = acc.reverse ++ xs.takeWhile p := by
  induction xs generalizing acc with
  | nil => simp [Rpc.takeWhileLoop]
  | cons x xs ih =>
    by_cases hx : p x = true
    · simp [Rpc.takeWhileLoop, hx, ih]
    · simp [Rpc.takeWhileLoop, hx]

private theorem rpc_pathPunct : Rpc.pathPunct = Spec.bytesOf "-._~!$&()*+,;=:@/?" := by decide +kernel
private theorem rpc_httpText : Rpc.httpText = Spec.bytesOf "http" := by decide +kernel
private theorem rpc_httpsText : Rpc.httpsText = Spec.bytesOf "https" := by decide +kernel
private theorem rpc_wsText : ([119, 115] : List UInt8) = Spec.bytesOf "ws" := by decide +kernel
private theorem rpc_wssText : ([119, 115, 115] : List UInt8) = Spec.bytesOf "wss" := by decide +kernel

private theorem rpc_isPathChar (b : UInt8) : Rpc.isPathChar b = Spec.isPathChar b := by
  simp only [Rpc.isPathChar, Spec.isPathChar, rpc_pathPunct]; rfl

private theorem rpc_pathOk : ∀ p : List UInt8, Rpc.pathOk p = Spec.pathOk p := by
  -- by induction on a bound of the length (not by recursion of the theorem itself, whose

  suffices key : ∀ n (p : List UInt8), p.length ≤ n → Rpc.pathOk p = Spec.pathOk p from
    fun p => key _ p (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro p hp
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  | succ n ih =>
    intro p hp
    rcases p with _ | ⟨c, _ | ⟨a, _ | ⟨d, rest⟩⟩⟩
    · rfl
    · simp [Rpc.pathOk, Spec.pathOk, rpc_isPathChar]
    · simp [Rpc.pathOk, Spec.pathOk, rpc_isPathChar]
    · by_cases hc : c = 0x25
      · subst hc; simp only [Rpc.pathOk, Spec.pathOk, ih rest (by simp at hp; omega)]; rfl
      · have ih' := ih (a :: d :: rest) (by simp at hp ⊢; omega)
        simp [Rpc.pathOk, Spec.pathOk, hc, rpc_isPathChar] at ih' ⊢
        rw [ih']

private theorem rpc_hostOk (h : List UInt8) : Rpc.hostOk h = Spec.hostOk h := by
  simp only [Rpc.hostOk, Spec.hostOk, Rpc.dotParts, Spec.dotParts, rpc_splitOn]; rfl

private theorem rpc_authOk (a : List UInt8) : Rpc.authOk a = Spec.authOk a := by
  simp only [Rpc.authOk, Spec.authOk, rpc_hostOk]; rfl

private theorem rpc_askAuthOk (d : Nat) (a : List UInt8) : Rpc.askAuthOk d a = Spec.askAuthOk d a := by
  simp only [Rpc.askAuthOk, Spec.askAuthOk, rpc_hostOk]; rfl

private theorem rpc_noDotSegment (p : List UInt8) : Rpc.noDotSegment p = Spec.noDotSegment p := by
  simp only [Rpc.noDotSegment, Spec.noDotSegment, rpc_takeWhileLoop, Rpc.slashParts, Spec.slashParts,
    rpc_splitOn, List.reverse_nil, List.nil_append]

private theorem rpc_rpcAsk (u : List UInt8) : Rpc.rpcAsk u = Spec.RpcAsk u := by
  simp only [Rpc.rpcAsk, Spec.RpcAsk, Rpc.isAskScheme, Spec.isAskScheme, rpc_httpText, rpc_httpsText,
    rpc_askAuthOk, rpc_pathOk, rpc_noDotSegment]; rfl

private theorem rpc_rpcUnreachable (u : List UInt8) : Rpc.rpcUnreachable u = Spec.RpcUnreachable u := by
  simp only [Rpc.rpcUnreachable, Spec.RpcUnreachable, Rpc.isHttpScheme, Spec.isHttpScheme, Rpc.isWsScheme,
    Spec.isWsScheme, rpc_httpText, rpc_httpsText, ← rpc_wsText, ← rpc_wssText, rpc_authOk, rpc_pathOk]; rfl

/-- **rpc_spec**. The core refuses URLs longer than 65,536 bytes and
unprefixed relative paths of exactly that length. Otherwise it uses the
three syntax classes. Only ASCII can pass the syntax checks. Source:
transport.py:101-116, httpx 0.28.1 _urlparse.py:218,268 and
_client.py:_merge_url (the client prepends a slash to a relative path). -/
theorem rpc_spec (u : List UInt8) : rpcClass u =
    (if u.length > 65536 ||
        (u.length == 65536 && u.head? != some 0x2F &&
          !u.contains 0x3A && !u.contains 0x3F)
     then .refuse else rpcClassOf u) := by
  simp only [rpcClass, Spec.rpcClassOf, rpc_rpcAsk, rpc_rpcUnreachable]

private theorem cli_class_acc (flag : Bool) (acc : List (Cli.Kind × List UInt8))
    (xs : List (List UInt8)) :
    Cli.classifyAll flag acc xs = acc.reverse ++ Cli.classifyAll flag [] xs := by
  induction xs generalizing flag acc with
  | nil => simp [Cli.classifyAll]
  | cons v vs ih =>
    cases flag <;> simp only [Cli.classifyAll]
    · split <;> rw [ih, ih _ [_]] <;> simp
    · rw [ih, ih _ [_]]; simp

private theorem cli_class_cons (v : List UInt8) (vs : List (List UInt8))
    (h : v ≠ [45,45]) :
    Cli.classifyAll false [] (v :: vs) = (Cli.classify v, v) :: Cli.classifyAll false [] vs := by
  rw [Cli.classifyAll, ite_eq_right (by simpa using h), cli_class_acc]
  rfl

private theorem cli_plain {v : List UInt8} (h : plain v = true) :
    v ≠ [45,45] ∧ Cli.classify v = .value := by
  cases v with
  | nil => exact ⟨by decide, rfl⟩
  | cons x xs =>
    simp [plain] at h
    exact ⟨by simp [h], by simp [Cli.classify, h]⟩

private theorem cli_joined (n : OptName) (v : List UInt8) :
    n.text ++ [61] ++ v ≠ [45,45] := by
  have hlen : 2 ≤ n.text.length := by cases n <;> decide
  intro he
  have := congrArg List.length he
  simp at this
  omega

private theorem cli_option (s : Cli.Seen) (n : OptName) (v : List UInt8) (j : Bool)
    (tail : List (List UInt8)) (h : (ArgItem.opt n v j).valuePlain = true) :
    Cli.consume s (Cli.classifyAll false [] ((ArgItem.opt n v j).tokens ++ tail)) =
      match Cli.store s (match n with
        | .rpc => .rpc | .pdf => .pdf | .sha256 => .sha256 | .signers => .signers
        | .searchBack => .back | .searchAhead => .ahead) v with
      | .reading s' => Cli.consume s' (Cli.classifyAll false [] tail)
      | w => w := by
  cases j
  · obtain ⟨hn, hv⟩ := cli_plain (v := v) h
    simp only [ArgItem.tokens, List.cons_append, List.nil_append]
    rw [cli_class_cons _ _ (by cases n <;> decide), cli_class_cons _ _ hn, hv]
    cases n <;> rfl
  · simp only [ArgItem.tokens, List.cons_append, List.nil_append]
    rw [cli_class_cons _ _ (cli_joined n v)]
    cases n <;> rfl

private theorem cli_noDash {it : ArgItem} (hp : it.valuePlain = true)
    (tail : List (List UInt8)) (w : List UInt8) (r : List (Cli.Kind × List UInt8)) :
    Cli.classifyAll false [] (it.tokens ++ tail) ≠ (.dashes, w) :: r := by
  have head (v : List UInt8) (vs : List (List UInt8)) (h : v ≠ [45,45])
      (h' : Cli.classify v ≠ .dashes) :
      Cli.classifyAll false [] (v :: vs) ≠ (.dashes, w) :: r := by
    rw [cli_class_cons _ _ h]
    exact fun he => h' (congrArg Prod.fst (List.cons.inj he).1)
  cases it with
  | pos v =>
    obtain ⟨hn, hv⟩ := cli_plain (v := v) hp
    exact head v tail hn (by rw [hv]; intro h; contradiction)
  | help l => cases l <;> apply head <;> first | decide | intro he; cases he
  | opt n v j =>
    cases j
    · apply head <;> cases n <;> first | decide | intro he; cases he
    · apply head
      · exact cli_joined n v
      · cases n <;> intro he <;> cases he

private theorem cli_int {v : List UInt8} (h : (decNat v).isSome = true) :
    Cli.intOf v = some (Int.ofNat ((decNat v).getD 0)) := by
  unfold decNat at h ⊢
  split
  · rename_i hv
    unfold Cli.intOf
    split
    · have hd := hv.2.2
      simp [show isDigit 45 = false from rfl] at hd
    · rw [show Cli.isDigitB = isDigit from rfl, ite_eq_left hv]
      rfl
  · rename_i hv
    rw [ite_eq_right hv] at h
    contradiction

private theorem cli_snoc {P : List ArgItem → Prop} (xs : List ArgItem)
    (base : P []) (step : ∀ xs x, P xs → P (xs ++ [x])) : P xs := by
  suffices h : ∀ ys : List ArgItem, P ys.reverse by simpa using h xs.reverse
  intro ys
  induction ys with
  | nil => exact base
  | cons y ys ih => rw [List.reverse_cons]; exact step _ _ ih

private theorem cli_last (xs : List ArgItem) (x : ArgItem) (n : OptName) :
    lastOpt (xs ++ [x]) n = match x with
      | .opt m v _ => if m = n then some v else lastOpt xs n
      | _ => lastOpt xs n := by
  cases x <;> simp [lastOpt]

private theorem cli_help (s : Cli.Seen) (l : Bool) (tail : List (List UInt8)) :
    Cli.consume s (Cli.classifyAll false [] ((ArgItem.help l).tokens ++ tail)) = .help := by
  cases l <;> simp only [ArgItem.tokens, List.cons_append, List.nil_append] <;>
    rw [cli_class_cons _ _ (by decide)] <;> rfl

private theorem cli_pos (s : Cli.Seen) (v : List UInt8) (hp : plain v = true)
    (tail : List (List UInt8))
    (ht : ∀ w r, Cli.classifyAll false [] tail ≠ (.dashes, w) :: r) :
    Cli.consume s (Cli.classifyAll false [] ((ArgItem.pos v).tokens ++ tail)) =
      Cli.consume (if s.evidence.isNone then Cli.takeEvidence s v else {s with extras := v :: s.extras})
        (Cli.classifyAll false [] tail) := by
  obtain ⟨hn, hv⟩ := cli_plain hp
  simp only [ArgItem.tokens, List.cons_append, List.nil_append]
  rw [cli_class_cons _ _ hn, hv, Cli.consume.eq_def]
  dsimp only
  split
  · generalize Cli.classifyAll false [] tail = ys at ht ⊢
    rcases ys with _ | ⟨⟨k,w⟩,r⟩
    · rfl
    · cases k <;> first | rfl | exact False.elim (ht _ _ rfl)
  · rfl

private def stopped : ArgStop → Cli.Went
  | .help => .help
  | .empty pdf => .error (ReportContract.emptyDocument pdf)

private theorem stop_append (xs : List ArgItem) (x : ArgItem) :
    firstStop (xs ++ [x]) = match firstStop xs with
      | some stop => some stop
      | none => match x with
        | .help _ => some .help
        | .opt .pdf [] _ => some (.empty true)
        | .opt .sha256 [] _ => some (.empty false)
        | _ => none := by
  simp only [firstStop, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem cli_prefix (xs : List ArgItem) (tail : List (List UInt8))
    (hok : xs.all (fun it => it.valuePlain && it.numberOk) = true)
    (hex : ¬ ((lastOpt xs .pdf).isSome = true ∧ (lastOpt xs .sha256).isSome = true))
    (ht : ∀ w r, Cli.classifyAll false [] tail ≠ (.dashes, w) :: r) :
    Cli.consume Cli.Seen.empty (Cli.classifyAll false [] (argvOf xs ++ tail)) =
      match firstStop xs with
      | some stop => stopped stop
      | none => Cli.consume
        { evidence := (positionals xs).head?, rpc := lastOpt xs .rpc, pdf := lastOpt xs .pdf,
          sha256 := lastOpt xs .sha256, signers := lastOpt xs .signers,
          back := (lastOpt xs .searchBack).map (fun v => Int.ofNat ((decNat v).getD 0)),
          ahead := (lastOpt xs .searchAhead).map (fun v => Int.ofNat ((decNat v).getD 0)),
          extras := (positionals xs).tail.reverse }
        (Cli.classifyAll false [] tail) := by
  induction xs using cli_snoc generalizing tail with
  | base => rfl
  | step xs x ih =>
    simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hok
    have hx : ¬ ((lastOpt xs .pdf).isSome = true ∧ (lastOpt xs .sha256).isSome = true) := by
      rintro ⟨hp,hs⟩
      apply hex
      cases x with
      | opt n _ _ => cases n <;> simp [cli_last, hp, hs]
      | _ => simp [cli_last, hp, hs]
    rw [show argvOf (xs ++ [x]) = argvOf xs ++ x.tokens by simp [argvOf],
      List.append_assoc, ih _ hok.1 hx (cli_noDash hok.2.1 _), stop_append]
    cases firstStop xs
    · cases x with
      | help l => rw [cli_help]; rfl
      | pos v =>
        rw [cli_pos _ _ hok.2.1 _ ht]
        rw [show positionals (xs ++ [.pos v]) = positionals xs ++ [v] by simp [positionals]]
        cases positionals xs <;> simp [cli_last, Cli.takeEvidence]
      | opt n v j =>
        rw [cli_option _ _ _ _ _ hok.2.1]
        have hn := hok.2.2
        cases n <;> simp [cli_last] at hex
        all_goals simp only [positionals, List.filterMap_append, List.filterMap_cons,
          List.filterMap_nil, List.append_nil, ↓reduceIte, cli_last, Cli.store]
        all_goals first | rfl | rw [cli_int (v := v) hn]; rfl | (cases v <;> first | rfl | simp [hex])
    · rfl

private theorem cli_number (xs : List ArgItem) (n : OptName) (d : Nat) :
    Cli.numberOr ((lastOpt xs n).map (fun v => Int.ofNat ((decNat v).getD 0))) d =
      Int.ofNat (numberOr xs n d) := by
  unfold numberOr
  cases lastOpt xs n <;> rfl

/-- **X17_args** . On an ordinary command line
(`argsShape`), reject the first empty document option, else give `argsOf`
(the last of repeated options, the defaults 8 and 64) or the range error. -/
theorem X17_args (items : List ArgItem) (h : argsShape items = true) :
    match firstStop items with
    | some stop => parseArgs (argvOf items) = stop.parsed
    | none =>
      ((argsOf items).back ≤ searchMost → (argsOf items).ahead ≤ searchMost →
        parseArgs (argvOf items) = .args (argsOf items)) ∧
      (searchMost < (argsOf items).back ∨ searchMost < (argsOf items).ahead →
        ∃ m, parseArgs (argvOf items) = .usage m ∧ rangeMessage <:+ m) := by
  simp only [argsShape, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_imp] at h
  obtain ⟨⟨⟨hall, hp⟩, hr⟩, hx⟩ := h
  have hv : items.all (fun it => it.valuePlain && it.numberOk) = true := by
    simp [List.all_eq_true] at hall ⊢
    exact fun x hm => ⟨(hall x hm).1.2, (hall x hm).2⟩
  have he := cli_prefix items [] hv (by simp_all) (by intro w r h; cases h)
  obtain ⟨v,hp⟩ := List.length_eq_one_iff.mp hp
  obtain ⟨u,hr⟩ := Option.isSome_iff_exists.mp hr
  rw [List.append_nil, hp, hr] at he
  cases hstop : firstStop items
  case some stop =>
    rw [hstop] at he
    rw [parseArgs, he]
    cases stop <;> rfl
  rw [hstop] at he
  have hb : searchBack = 8 := rfl
  have ha : searchAhead = 64 := rfl
  have hm : Cli.msgRange = rangeMessage := by decide +kernel
  simp only [parseArgs, he, ↓reduceIte, Cli.classifyAll, Cli.consume,
    Cli.finish, List.head?_cons, List.tail_cons, List.reverse_nil, ne_eq, not_true_eq_false,
    cli_number, argsOf, hp, hr, hb, ha, hm, searchMost]
  simp only [Int.ofNat_eq_natCast]
  split
  · exact ⟨fun _ _ => rfl, by omega⟩
  · exact ⟨by omega, fun _ => ⟨_,rfl,[],rfl⟩⟩

/-- **X17_help**. In every prefix covered by HelpFirst the first
help or empty document option wins. When no such option precedes
the given help flag, it wins even over a later usage error. -/
theorem X17_help (items : List ArgItem) (h : HelpFirst items) :
    parseArgs (argvOf items) = ((firstStop items).getD .help).parsed := by
  obtain ⟨pre,l,post,rfl,hp,_,hx⟩ := h
  have he := cli_prefix pre ((ArgItem.help l).tokens ++ argvOf post) hp hx
    (cli_noDash (it := .help l) rfl _)
  rw [cli_help] at he
  rw [parseArgs, show argvOf (pre ++ .help l :: post) =
    argvOf pre ++ ((ArgItem.help l).tokens ++ argvOf post) by simp [argvOf], he]
  have keep (prior more : List ArgItem) (a : ArgStop) (ha : firstStop prior = some a) :
      firstStop (prior ++ more) = some a := by
    induction more using cli_snoc with
    | base => simpa using ha
    | step xs x ih => rw [← List.append_assoc, stop_append, ih]
  rw [show pre ++ .help l :: post = (pre ++ [.help l]) ++ post by simp]
  cases hs : firstStop pre with
  | none => rw [keep (pre ++ [ArgItem.help l]) post .help (by rw [stop_append, hs])]; rfl
  | some a => rw [keep (pre ++ [ArgItem.help l]) post a (by rw [stop_append, hs])]; cases a <;> rfl

private theorem cli_utf8 (acc : List Nat) (bs : List UInt8) :
    Cli.utf8Loop acc bs = (utf8Decode bs).map (acc.reverse ++ ·) := by
  fun_induction Cli.utf8Loop acc bs <;>
    rw [utf8Decode.eq_def] <;>
    (repeat first | rw [ite_eq_left (by assumption)] | rw [ite_eq_right (by assumption)] | dsimp only) <;>
    simp_all only [Option.map_none, Option.map_some, List.reverse_cons, List.append_nil,
      Option.map_map, Function.comp_def, List.append_assoc, List.singleton_append] <;> rfl

private theorem cli_hexVal (c : Nat) :
    Cli.hexValC c = if c < 128 then hexVal c.toUInt8 else none := by
  unfold Cli.hexValC hexVal
  by_cases h : c < 128
  · have h' : c.toUInt8.toNat = c := by simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
    rw [ite_eq_left h]
    simp only [UInt8.le_iff_toNat_le, UInt8.toNat_ofNat, h']
    repeat' split
    all_goals first | rfl | omega | congr 1 <;> omega
  · rw [ite_eq_right h]
    repeat' split
    all_goals first | rfl | omega

private theorem cli_fromhex (acc : List UInt8) (cs : List Nat) :
    Cli.fromhexLoop acc cs = (fromhexSpec (cs.map lowerC)).map (acc.reverse ++ ·) := by
  -- by induction on a bound of the length (not by well-founded recursion of the theorem, whose

  suffices key : ∀ n (acc : List UInt8) (cs : List Nat), cs.length ≤ n →
      Cli.fromhexLoop acc cs = (fromhexSpec (cs.map lowerC)).map (acc.reverse ++ ·) from
    key _ acc cs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro acc cs hcs
    cases cs with
    | nil => simp [Cli.fromhexLoop, fromhexSpec]
    | cons _ _ => simp at hcs
  | succ n ih =>
    intro acc cs hcs
    cases cs with
    | nil => simp [Cli.fromhexLoop, fromhexSpec]
    | cons c rest =>
      rw [Cli.fromhexLoop.eq_def, List.map_cons, fromhexSpec.eq_def]
      simp only [show Cli.lowerC = lowerC from rfl]
      split
      · exact ih acc rest (by simp at hcs; omega)
      · cases rest with
        | nil => rfl
        | cons d tail =>
          have htail : tail.length ≤ n := by simp at hcs; omega
          simp only [List.map_cons, cli_hexVal]
          by_cases hc : lowerC c < 128
          · by_cases hd : lowerC d < 128
            · simp only [hc, hd, and_self, ↓reduceIte]
              cases hexVal (lowerC c).toUInt8 <;> cases hexVal (lowerC d).toUInt8 <;>
                simp [ih _ tail htail, Function.comp_def]
            · cases hexVal (lowerC c).toUInt8 <;> simp [hc, hd]
          · simp [hc]

/-- **X17_digest** . `digestOfText` is
`bytes.fromhex(text.strip().lower())`: blanks between pairs allowed, a text of blanks is the
empty digest (which then mismatches), no length check. -/
theorem X17_digest (t : List UInt8) : digestOfText t = digestOfTextSpec t := by
  unfold digestOfText digestOfTextSpec
  rw [cli_utf8]
  cases utf8Decode t <;> simp [cli_fromhex, show Cli.isPySpace = isPySpace from rfl]

/-- **X8_text** . The printed JSON is `resultText`, byte for
byte. -/
theorem X8_text (o : Outcome) (r : Report) : resultJson o r = resultText o r := by
  exact BProof.resultJson_eq o r

private theorem identity_questions (cid : Nat) (g : Option (List UInt8)) (ans : List Answer)
    (P : Question → Prop) (hc : P .chainId) (hb : P (.block (.num 0) false)) :
    ∀ q ∈ (identityOf cid g ans).questions, P q := by
  unfold identityOf
  repeat' split
  all_goals simp [SubRun.questions, hc, hb]

private theorem fresh_questions (env : FreshEnv) (ans : List Answer) (P : Question → Prop)
    (hc : P .chainId) (hb : ∀ b, P (.block b false)) (hr : ∀ h, P (.receipt h)) :
    ∀ q ∈ (freshCheckRun env ans).questions, P q := by
  rw [fresh_spec]
  unfold freshOf
  split
  · simp [SubRun.questions]
  · simp [SubRun.questions]
  split
  · simp [SubRun.questions]
  have hi := identity_questions env.chainId env.genesis ans P hc (hb _)
  generalize identityOf env.chainId env.genesis ans = r at hi ⊢
  have hf : ∀ q ∈ freshFour env, P q := by simp [freshFour, hb, hr]
  have ht (k : Nat) : ∀ q ∈ (freshFour env).take k, P q :=
    fun q h => hf q (List.mem_of_mem_take h)
  cases r with
  | done x qs w =>
    cases x with
    | pass =>
      change ∀ q ∈ qs, P q at hi
      dsimp only
      split <;> simp only [SubRun.questions] <;> intro q h <;> rcases List.mem_append.mp h with h | h
      all_goals first | exact hi q h | exact ht _ q h | exact hf q h
    | _ => exact hi
  | _ => exact hi

private theorem locate_questions (env : LocateEnv) (ans : List Answer) (P : Question → Prop)
    (hb : ∀ b, P (.block b false)) (hr : ∀ h, P (.receipt h)) (hn : P (.nonce env.sender))
    (hf : ∀ n, P (.block (.num n) true)) :
    ∀ q ∈ (locateRun env ans).questions, P q := by
  let ok := fun (m : Move LocateState LocateEnd) => ∀ q s, m = .ask q s → P q ∧ s.env = env
  have next (s : LocateState) (h : s.env = env) (cs : List Cand) : ok (nextCandidate s cs) := by
    cases cs <;> simp [ok, nextCandidate, h, hn, hr]
  have start : ok (locateStart env) := by
    unfold locateStart
    dsimp only
    split
    · simp [ok]
    · simp [ok]
    · split
      · simp [ok]
      · exact next _ rfl _
    · simp [ok]
  have step (s : LocateState) (h : s.env = env) (a : Answer) : ok (locateStep s a) := by
    unfold locateStep
    repeat' first | exact next s h _ | split
    all_goals simp [ok, unavailableBy, h, hr, hb, hf]
    split <;> simp [hf]
  suffices ∀ (m : Move LocateState LocateEnd) (acc : List Question), ok m → (∀ q ∈ acc, P q) →
      ∀ q ∈ (drive locateStep LocateState.work m ans acc).questions, P q by
    exact this _ [] start (by simp)
  induction ans with
  | nil =>
    intro m acc hm ha
    cases m with
    | ask q s =>
      have hq := (hm q s rfl).1
      simpa only [drive, SubRun.questions, List.mem_reverse, List.forall_mem_cons] using And.intro hq ha
    | _ => simpa [drive, SubRun.questions] using ha
  | cons a as ih =>
    intro m acc hm ha
    cases m with
    | ask q s =>
      obtain ⟨hq, he⟩ := hm q s rfl
      rw [drive]
      exact ih _ _ (step s he a) (List.forall_mem_cons.mpr ⟨hq, ha⟩)
    | _ => simpa [drive, SubRun.questions] using ha

private theorem verify_questions (e : Evidence) (doc : Option Document) (st : Option (List StatedTime))
    (back ahead : Nat) (now : Moment) (ans : List Answer) (P : Question → Prop)
    (hc : P .chainId) (hb : ∀ b, P (.block b false)) (hr : ∀ h, P (.receipt h))
    (hn : ∀ t, e.transaction = some t → P (.nonce t.sender))
    (hf : ∀ n, P (.block (.num n) true)) :
    ∀ q ∈ (verifyRun e doc st back ahead now ans).questions, P q := by
  have join {xs ys : List Question} (hx : ∀ q ∈ xs, P q) (hy : ∀ q ∈ ys, P q) :
      ∀ q ∈ xs ++ ys, P q := fun q h => (List.mem_append.mp h).elim (hx q) (hy q)
  have fresh (inc loc env fs qs w) (h : ∀ q ∈ qs, P q) :
      ∀ q ∈ (freshStage e inc st loc env fs qs w ans doc).questions, P q := by
    have hq := fresh_questions env (ans.drop qs.length) P hc hb hr
    unfold freshStage
    generalize freshCheckRun env (ans.drop qs.length) = z at hq ⊢
    cases z with
    | done x qs' w' =>
      cases x with
      | valid b =>
        dsimp only
        split <;> exact join h hq
      | verdict => exact join h hq
    | _ => exact join h hq
  rw [machine_verify]
  unfold verifyOf
  rcases ht : e.transaction with _ | t
  · simp [SubRun.questions]
  rcases e.inclusion with _ | inc
  · simp [SubRun.questions]
  dsimp only
  split
  · simp [SubRun.questions]
  split
  · simp [SubRun.questions]
  split <;> try solve | simp [SubRun.questions]
  rename_i cid raw n i _ _ _ _
  rcases senderBytes t with _ | s20
  · simp [SubRun.questions]
  rcases payload e.commitment with _ | pl
  · simp [SubRun.questions]
  dsimp only
  have hi := identity_questions cid e.network.genesisHash ans P hc (hb _)
  rw [← identity_spec] at hi
  generalize identityRun cid e.network.genesisHash ans = z at hi ⊢
  cases z with
  | done x qs w =>
    cases x with
    | pass =>
      dsimp only
      split
      · split
        · exact hi
        rcases optAll (e.otherAttempts.map hexBytes) with _ | others
        · exact hi
        let env := locEnv t cid s20 pl raw others n back ahead
        have hl := locate_questions env (ans.drop qs.length) P hb hr (hn t ht) hf
        dsimp only
        generalize locateRun env (ans.drop qs.length) = y at hl ⊢
        cases y with
        | done x' qs' w' =>
          cases x' with
          | found => exact fresh _ _ _ _ _ _ (join hi hl)
          | verdict => exact join hi hl
        | _ => exact join hi hl
      · exact fresh _ _ _ _ _ _ hi
    | _ => exact hi
  | _ => exact hi

private theorem address_question {v : Json} {s : List UInt8} (h : addressText v = some s) :
    QuestionOk (.nonce s) = true := by
  unfold addressText at h
  split at h <;> try contradiction
  rename_i cs _
  split at h <;> try contradiction
  rename_i hc
  obtain ⟨hl,ha⟩ := hc
  cases h
  change ((cs.map Nat.toUInt8).length == 40 && _) = true
  rw [Bool.and_eq_true, beq_iff_eq, List.length_map, List.all_eq_true]
  refine ⟨hl, ?_⟩
  intro b hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
  have hd := List.all_eq_true.mp ha c hc
  have lt : c < 256 := by
    simp [isHexLower, lowerC] at hd
    split at hd <;> simp at hd <;> omega
  simpa [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt lt] using hd

private theorem transaction_question {v : Json} {t : SignedTx} (h : signedTxOf v = some t) :
    QuestionOk (.nonce t.sender) = true := by
  cases v <;> simp only [signedTxOf] at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hs
  cases h
  obtain ⟨_, _, hd⟩ := Option.bind_eq_some_iff.mp hs
  exact address_question hd

private theorem sender_question {v : Json} {e : Evidence} {t : SignedTx}
    (h : evidenceOf v = some e) (ht : e.transaction = some t) :
    QuestionOk (.nonce t.sender) = true := by
  cases v <;> simp only [evidenceOf] at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i txEq _ _ _
  split at h <;> try contradiction
  cases h
  dsimp only at ht
  rw [ht] at txEq
  unfold optField at txEq
  split at txEq <;> try solve | cases txEq
  obtain ⟨_, hs, he⟩ := Option.map_eq_some_iff.mp txEq
  cases he
  exact transaction_question hs

/-- **questions_ok** . For evidence as the validator gives it, every question
verify asks is well formed, and every nonce question carries the file's sender text. Source:
checks.py:129; chain.py:189-190. -/
theorem questions_ok {v : Json} {e : Evidence} (hv : evidenceOf v = some e) {doc : Option Document}
    {st : Option (List StatedTime)} {back ahead : Nat} {now : Moment} {ans : List Answer} :
    ∀ q ∈ (verifyRun e doc st back ahead now ans).questions, QuestionOk q = true ∧
      ∀ s, q = .nonce s → ∃ t, e.transaction = some t ∧ s = t.sender := by
  apply verify_questions
  · simp [QuestionOk]
  · simp [QuestionOk]
  · simp [QuestionOk]
  · intro t ht
    refine ⟨sender_question hv ht, ?_⟩
    intro s hs
    exact ⟨t, ht, (Question.nonce.inj hs).symm⟩
  · simp [QuestionOk]

private theorem read_kinds {α β : Type} {f : α → Option β} {x : Read α} {y : Read β}
    (e : viewRead f x = y) (ok : ∀ a, x = .ok a → (f a).isSome = true) :
    (x = .absent ↔ y = .absent) ∧ (x = .malformed ↔ y = .malformed) := by
  subst y
  cases x with
  | ok a =>
    obtain ⟨b, h⟩ := Option.isSome_iff_exists.mp (ok a rfl)
    simp [viewRead, h]
  | _ => simp [viewRead]

/-- **X14_class** . The readers classify as the Python does: `null`, malformed
and well formed agree with `blockOf`, `fullBlockOf` and `receiptOf`, whatever the views drop (a
block with an unreadable entry is malformed, not read). -/
theorem X14_class {d : JsonDoc} {v : Json} (h : Holds d v) :
    (readBlock d = .absent ↔ blockOf v = .absent) ∧ (readBlock d = .malformed ↔ blockOf v = .malformed) ∧
    (readFullBlock d = .absent ↔ fullBlockOf v = .absent) ∧
    (readFullBlock d = .malformed ↔ fullBlockOf v = .malformed) ∧
    (readReceipt d = .absent ↔ receiptOf v = .absent) ∧ (readReceipt d = .malformed ↔ receiptOf v = .malformed) := by
  obtain ⟨ba, bm⟩ := read_kinds (X14_block h) (block_checked h).2
  obtain ⟨fa, fm⟩ := read_kinds (X14_fullBlock h) (full_checked h).2
  obtain ⟨ra, rm⟩ := read_kinds (X14_receipt h) (fun _ _ => rfl)
  exact ⟨ba, bm, fa, fm, ra, rm⟩

/-- **no_finalized_full** . verify never asks a full block by the `finalized`
tag (locate asks full blocks by number only), so `fullHeights` misses no full-block question. -/
theorem no_finalized_full {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} :
    ∀ q ∈ (verifyRun e doc st back ahead now ans).questions, q ≠ .block .finalized true := by
  apply verify_questions <;> simp

/-- **R12b_order** . Every full block locate asks comes after the finalized head
it read, at or below that head, at or below `stated + ahead`, and at or above
`max 1 (stated - back)`. -/
theorem R12b_order {env : LocateEnv} {ans : List Answer} {k n : Nat}
    (hk : (locateRun env ans).questions[k]? = some (.block (.num n) true)) :
    ∃ j d hb, j < k ∧ (locateRun env ans).questions[j]? = some (.block .finalized false) ∧
      ans[j]? = some (.result d) ∧ readBlock d = .ok hb ∧ n ≤ hb.number ∧ n ≤ env.statedNumber + env.ahead ∧
      max 1 (env.statedNumber - env.back) ≤ n := by
  obtain ⟨_, _, _, m, hm, _, head⟩ := r12_locate env ans
  have hmem := r12_full_mem (List.mem_of_getElem? hk)
  rw [hm, List.mem_range'_1] at hmem
  obtain ⟨j, d, hb, hq, ha, hr, hbnd, hp⟩ := head (by omega)
  exact ⟨j, d, hb, hp k n hk, hq, ha, hr, by omega, by omega, hmem.1⟩

theorem R12a_all {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} :
    (verifyRun e doc st back ahead now ans).work ≤ 36 ∧
    (e.kind ≠ .evidenceBeforeFinality → (verifyRun e doc st back ahead now ans).work ≤ 1) := by
  exact (r12_verify e doc st back ahead now ans).1

private theorem candidate_loop (env : LocateEnv) (n : Nat) (os : List (List UInt8))
    (cs : List Transaction.Checked) (w : Nat) (hlen : cs.length ≤ siblings + 1) :
    match candidatesLoop env n os cs w with
    | .error k => candidates env n os w (cs.map fun c => ⟨c.raw, c.hash⟩) = .error k
    | .ok (ds, k) => ds.length ≤ siblings + 1 ∧
        candidates env n os w (cs.map fun c => ⟨c.raw, c.hash⟩) = .ok (k, ds.map fun c => ⟨c.raw, c.hash⟩) := by
  induction os generalizing cs w with
  | nil => exact ⟨hlen, rfl⟩
  | cons o os ih =>
    rw [candidatesLoop, candidates, List.length_map]
    by_cases h : siblings < cs.length
    · rw [ite_eq_left h, ite_eq_left h]; exact ⟨hlen, rfl⟩
    rw [ite_eq_right h, ite_eq_right h]
    rw [recover]
    cases Transaction.check o env.chainId env.sender20 (some env.expected) with
    | error err =>
      cases err with
      | noReason => rfl
      | reason => exact ih cs (w + 1) hlen
    | ok t =>
      have he : ((cs.map (fun c => Cand.mk c.raw c.hash)).any (fun c => decide (c.hash = t.hash)) = false) ↔
          cs.all (fun c => c.hash != t.hash) = true := by
        simp [List.any_eq_false, List.all_eq_true]
      dsimp only
      simp only [he]
      by_cases heq : t.intent.nonce = n ∧ cs.all (fun c => c.hash != t.hash) = true
      · simp only [ite_eq_left heq]
        have hh := ih (cs ++ [t]) (w + 1) (by simp; omega)
        simpa only [List.map_append, List.map_cons, List.map_nil] using hh
      · simp only [ite_eq_right heq]
        exact ih cs (w + 1) hlen

private theorem drive_prefix {σ α : Type} (step : σ → Answer → Move σ α) (work : σ → Nat)
    (m : Move σ α) (as : List Answer) (acc pre : List Question) :
    drive step work m as (acc ++ pre) = after pre.reverse 0 (drive step work m as acc) := by
  induction as generalizing m acc with
  | nil => cases m <;> simp [drive, after]
  | cons a as ih =>
    cases m with
    | ask q s =>
      rw [drive, drive]
      exact ih _ (q :: acc)
    | _ => simp [drive, after]

private theorem locate_cons (q : Question) (s : LocateState) (a : Answer) (as : List Answer) :
    drive locateStep LocateState.work (.ask q s) (a :: as) [] =
      after [q] 0 (drive locateStep LocateState.work (locateStep s a) as []) := by
  rw [drive]
  exact drive_prefix _ _ _ _ [] [q]

private theorem after_questions {α} (q : Question) (r : SubRun α) :
    (after [q] 0 r).questions = q :: r.questions := by cases r <;> rfl

private theorem receipt_prefix (s : LocateState) (cs : List Cand) (ans : List Answer) :
    ((drive locateStep LocateState.work (nextCandidate s cs) ans []).questions.takeWhile
      (fun q => !isNonce q)).filterMap receiptHash <+: cs.map (·.hash) := by
  induction cs generalizing s ans with
  | nil =>
    cases ans with
    | nil => simp [nextCandidate, drive, SubRun.questions, isNonce]
    | cons => simp [nextCandidate, locate_cons, after_questions, isNonce]
  | cons c cs ih =>
    cases ans with
    | nil => simp [nextCandidate, drive, SubRun.questions, isNonce, receiptHash]
    | cons a as =>
      simp only [nextCandidate, locate_cons, after_questions, List.takeWhile_cons,
        show isNonce (.receipt c.hash) = false from rfl, Bool.not_false, ↓reduceIte, List.filterMap_cons,
        show receiptHash (.receipt c.hash) = some c.hash from rfl, List.map_cons,
        List.cons_prefix_cons, true_and]
      cases a with
      | result d =>
        simp only [locateStep]
        cases readReceipt d with
        | absent => exact ih _ _
        | malformed => simp [unavailableBy, drive, SubRun.questions]
        | ok r =>
          cases as with
          | nil => simp [drive, SubRun.questions, isNonce, List.filterMap_cons, receiptHash]
          | cons b bs =>
            simp only [locate_cons, after_questions, List.takeWhile_cons, isNonce, Bool.not_false,
              ↓reduceIte, List.filterMap_cons, receiptHash]
            cases b with
            | result d' =>
              simp only [locateStep]
              cases readBlock d' with
              | absent | malformed => simp [unavailableBy, drive, SubRun.questions]
              | ok k =>
                dsimp only
                split
                · simp [drive, SubRun.questions]
                · exact ih _ _
            | _ => simp [locateStep, unavailableBy, drive, SubRun.questions]
      | _ => simp [locateStep, unavailableBy, drive, SubRun.questions]

private theorem scan_cost (s : LocateState) (xs : List JsonDoc) (i w : Nat) (z : ScanEnd)
    (hz : scanListed s xs i w = z) :
    match (generalizing := false) z with
    | .next => True
    | .verdict _ k | .refused k | .ask _ _ k => k ≤ w + 2 := by
  induction xs generalizing i with
  | nil =>
    rw [scanListed] at hz
    subst z
    trivial
  | cons d ds ih =>
    rw [scanListed] at hz
    split at hz
    · subst z; exact Nat.le_add_right _ _
    split at hz
    · exact ih _ hz
    simp only [recover] at hz
    repeat' split at hz
    all_goals subst z; dsimp only; simp_all only [Prod.mk.injEq, Recovered.checked.injEq, Recovered.decoded.injEq] <;> omega

private theorem search_cost (s : LocateState) (q : Question) (as : List Answer)
    (acc : List Question) :
    (drive locateStep LocateState.work (.ask q s) as acc).work ≤
      s.work + (match s.stage with | .found .. => 0 | _ => 2) := by
  induction as generalizing s q acc with
  | nil => simp [drive, SubRun.work]
  | cons a as ih =>
    have next (cs : List Cand) :
        (drive locateStep LocateState.work (nextCandidate s cs) as (q :: acc)).work ≤ s.work + 2 := by
      cases cs <;> rw [nextCandidate] <;> exact ih _ _ _
    rw [drive]
    cases a with
    | result d =>
      simp only [locateStep]
      cases hs : s.stage with
      | search n hi =>
        dsimp only
        split
        · simp [unavailableBy, drive, SubRun.work]
        · simp [unavailableBy, drive, SubRun.work]
        rename_i b _
        have hc := scan_cost s b.transactions 0 s.work _ rfl
        generalize scanListed s b.transactions 0 s.work = z at hc ⊢
        cases z with
        | next =>
          dsimp only
          split
          · exact ih _ _ _
          · simp [unavailableBy, drive, SubRun.work]
        | ask c i w =>
          exact Nat.le_trans (ih _ _ _) (by simpa using hc)
        | _ => simpa [drive, SubRun.work] using hc
      | _ =>
        dsimp only
        repeat' split
        all_goals first | exact next _ | exact ih _ _ _ | simp [unavailableBy, drive, SubRun.work]
    | _ => simp [locateStep, unavailableBy, drive, SubRun.work]

/-- **locate_start** . locate's first check: a refusal is
`invalid` with its `LOCAL` reason before any question, a chain id of 0 refuses the run; then the
candidates are `candidatesLoop`'s (at most `2 * siblings` other attempts checked, at most 17
candidates, distinct hashes), the receipts it asks before its nonce question are for a prefix of
them in order, and its work is at most the candidates' checks and 2 more (one listed
transaction's `decodeTx` and `check`). -/
theorem locate_start (env : LocateEnv) (ans : List Answer) :
    (∀ r, Transaction.check env.raw env.chainId env.sender20 (some env.expected) = .error (.reason r) →
      locateRun env ans = .done (.verdict ⟨.invalid, localReason r⟩) [] 1) ∧
    (Transaction.check env.raw env.chainId env.sender20 (some env.expected) = .error .noReason →
      locateRun env ans = .refused .chainIdZero [] 1) ∧
    (∀ first, Transaction.check env.raw env.chainId env.sender20 (some env.expected) = .ok first →
      (∀ w₀, candidatesLoop env first.intent.nonce (env.others.take (2 * siblings)) [first] 1 = .error w₀ →
        locateRun env ans = .refused .chainIdZero [] w₀) ∧
      (∀ cs w₀, candidatesLoop env first.intent.nonce (env.others.take (2 * siblings)) [first] 1 = .ok (cs, w₀) →
        cs.length ≤ siblings + 1 ∧
        ((locateRun env ans).questions.takeWhile (fun q => !isNonce q)).filterMap receiptHash <+: cs.map (·.hash) ∧
        (locateRun env ans).work ≤ w₀ + 2)) := by
  refine ⟨fun r h => ?_, fun h => ?_, fun first h => ?_⟩
  · simp [locateRun, locateStart, recover, h, drive]
  · simp [locateRun, locateStart, recover, h, drive]
  have hc := candidate_loop env first.intent.nonce (env.others.take (2 * siblings)) [first] 1
    (by simp)
  constructor
  · intro w₀ he
    rw [he] at hc
    simp only [List.map_cons, List.map_nil] at hc
    simp [locateRun, locateStart, recover, h, hc, drive]
  · intro cs w₀ he
    rw [he] at hc
    obtain ⟨hlen, heq⟩ := hc
    simp only [List.map_cons, List.map_nil] at heq
    let s : LocateState := ⟨w₀, env, env.sender.map lowerAscii, first.intent.nonce, .nonce⟩
    let ds := cs.map (fun c => Cand.mk c.raw c.hash)
    have run : locateRun env ans = drive locateStep LocateState.work (nextCandidate s ds) ans [] := by
      simp only [locateRun, locateStart, recover, h, heq]
      rfl
    rw [run]
    refine ⟨hlen, ?_, ?_⟩
    · simpa only [ds, List.map_map, Function.comp_def] using receipt_prefix s ds ans
    · cases ds <;> rw [nextCandidate] <;> exact search_cost _ _ _ _

/-- **R9d_locate_candidate** . A `null` receipt for a
candidate (before the nonce question) is never a verdict: the next question is the next
candidate's receipt or the nonce question. -/
theorem R9d_locate_candidate {env : LocateEnv} {ans : List Answer} {j : Nat} {h : List UInt8} {d : JsonDoc}
    (hj : (locateRun env ans).questions[j]? = some (.receipt h))
    (hbefore : ∀ m ≤ j, ∀ q, (locateRun env ans).questions[m]? = some q → isNonce q = false)
    (ha : ans[j]? = some (.result d)) (hnull : Holds d .null) :
    ∃ q, (locateRun env ans).questions[j + 1]? = some q ∧ (isReceipt q = true ∨ isNonce q = true) := by
  obtain ⟨pre,s,hk,hs,hr⟩ := r9_locate_position hj ha
  cases ht : s.stage <;> rw [ht] at hs <;> simp at hs
  · rename_i c cs
    simp only [locateStep, ht, r9_null_receipt hnull] at hr
    rw [hr, ← hk]
    cases cs with
    | nil =>
      refine ⟨.nonce s.env.sender, ?_, .inr rfl⟩
      exact r9_follow locateStep LocateState.work {s with stage := .nonce} (.nonce s.env.sender)
        (ans.drop (pre.length + 1)) pre (.receipt h)
    | cons c cs =>
      refine ⟨.receipt c.hash, ?_, .inl rfl⟩
      exact r9_follow locateStep LocateState.work {s with stage := .byReceipt c cs} (.receipt c.hash)
        (ans.drop (pre.length + 1)) pre (.receipt h)
  · obtain ⟨_,u,hu⟩ := hs
    obtain ⟨m,hm,he⟩ := List.mem_iff_getElem.mp hu
    obtain ⟨tail,htail⟩ := r9_prefix locateStep LocateState.work (locateStep s (.result d))
      (ans.drop (j+1)) (.receipt h :: pre.reverse)
    have hn := hbefore m (by omega) (.nonce u) (by
      rw [hr, htail, List.reverse_cons, List.reverse_reverse, List.append_assoc,
        List.getElem?_append_left hm, List.getElem?_eq_getElem hm, he])
    contradiction

theorem R9d_locate_post {env : LocateEnv} {ans : List Answer} {x : LocateEnd} {qs : List Question} {w j m n : Nat}
    {h : List UInt8} {d : JsonDoc}
    (hrun : locateRun env ans = .done x qs w) (hj : qs[j]? = some (.receipt h))
    (hm : m < j) (hfull : qs[m]? = some (.block (.num n) true))
    (ha : ans[j]? = some (.result d)) (hnull : Holds d .null) :
    x = .verdict ⟨.unavailable, .pruned⟩ ∧ qs.length = j + 1 := by
  have hq : (locateRun env ans).questions[j]? = some (.receipt h) := by rw [hrun]; exact hj
  obtain ⟨pre,s,hk,hs,hr⟩ := r9_locate_position hq ha
  cases ht : s.stage <;> rw [ht] at hs <;> simp at hs
  · obtain ⟨tail,htail⟩ := r9_prefix locateStep LocateState.work (locateStep s (.result d))
      (ans.drop (j+1)) (.receipt h :: pre.reverse)
    rw [← hr, hrun, SubRun.questions, List.reverse_cons, List.reverse_reverse, List.append_assoc] at htail
    have hlt : m < pre.length := by omega
    rw [htail, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hfull
    exact (hs.2 n (List.mem_iff_getElem.mpr ⟨m,hlt,Option.some.inj hfull⟩)).elim
  · simp only [locateStep, ht, r9_null_receipt hnull, unavailableBy, drive] at hr
    rw [hr] at hrun
    cases hrun
    simp [hk]

/-- **R9_null_locate**. Any missing block stops location there, including
a candidate's block, the finalized head and any full search block. -/
theorem R9_null_locate {env : LocateEnv} {ans : List Answer} {j : Nat} {q : Question} {d : JsonDoc}
    (hj : (locateRun env ans).questions[j]? = some q) (ha : ans[j]? = some (.result d))
    (hnull : ((∃ tag, q = .block tag false) ∧ readBlock d = .absent) ∨
      (∃ n, q = .block (.num n) true ∧ readFullBlock d = .absent)) :
    ∃ w, locateRun env ans = .done (.verdict ⟨.unavailable, .providerUnreachable⟩) ((locateRun env ans).questions) w ∧
      (locateRun env ans).questions.length = j + 1 := by
  obtain ⟨pre,s,hk,hs,hr⟩ := r9_locate_position hj ha
  have he : locateStep s (.result d) = unavailableBy s .providerUnreachable := by
    rcases hnull with ⟨⟨tag,rfl⟩,hb⟩ | ⟨n,rfl,hb⟩
    all_goals
      cases ht : s.stage <;> rw [ht] at hs <;> simp at hs
    all_goals simp [locateStep, ht, hb]
  rw [he] at hr
  obtain ⟨hlen,w,hw⟩ := r9_stop hk hr
  exact ⟨w,hw,hlen.symm⟩

private theorem listed_items (d : JsonDoc) {xs : List JsonDoc} (h : d.mapItems listedEntry = some xs) :
    ∀ x ∈ xs, ∃ l, readListed x = some l := by
  let f := fun (acc : List JsonDoc) (v : JsonDoc) => (listedEntry v).map (· :: acc)
  let good := fun (ys : List JsonDoc) => ∀ x ∈ ys, ∃ l, readListed x = some l
  have add (acc : List JsonDoc) (v : JsonDoc) (ys : List JsonDoc) (ha : good acc)
      (he : f acc v = some ys) : good ys := by
    cases hv : readListed v with
    | none => simp [f, listedEntry, hv] at he
    | some l =>
      simp [f, listedEntry, hv] at he
      subst ys
      exact List.forall_mem_cons.mpr ⟨⟨l, hv⟩, ha⟩
  have loop (fuel i : Nat) (acc ys : List JsonDoc) (ha : good acc)
      (he : Checker.Json.itemsFold d.text d.stop f fuel i acc = some ys) : good ys := by
    induction fuel generalizing i acc with
    | zero => simp [Checker.Json.itemsFold] at he
    | succ fuel ih =>
      rw [Checker.Json.itemsFold] at he
      split at he <;> try contradiction
      split at he <;> try contradiction
      rename_i hs
      have hg := add _ _ _ ha hs
      dsimp only at he
      split at he
      · exact ih _ _ hg he
      split at he <;> try contradiction
      cases he
      exact hg
  unfold JsonDoc.mapItems at h
  obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
  suffices good ys by simpa [good] using this
  unfold JsonDoc.foldItems at hy
  split at hy <;> try contradiction
  dsimp only at hy
  split at hy
  · cases hy; simp [good]
  · exact loop _ _ [] ys (by simp [good]) hy

private theorem full_listed {d : JsonDoc} {b : FullBlock} (hb : readFullBlock d = .ok b) :
    ∀ x ∈ b.transactions, ∃ l, readListed x = some l := by
  unfold readFullBlock at hb
  split at hb <;> try contradiction
  split at hb <;> try contradiction
  split at hb <;> try contradiction
  rename_i hm
  split at hb <;> try contradiction
  cases hb
  exact listed_items _ hm

private theorem scan_first (s : LocateState) (xs : List JsonDoc) (i : Nat)
    (hx : ∀ x ∈ xs, ∃ l, readListed x = some l) :
    match ((xs.filterMap readListed).zipIdx i |>.find?
      (fun p => p.1.sender == s.senderLower && s.nonce ≤ p.1.nonce)).map (fun p => (p.2, p.1)) with
    | none => scanListed s xs i s.work = .next
    | some (j, l) => l.sender = s.senderLower ∧ s.nonce ≤ l.nonce ∧
        ∃ d, readListed d = some l ∧ scanListed s xs i s.work = scanListed s [d] j s.work := by
  induction xs generalizing i with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨l, hl⟩ := hx d (by simp)
    simp only [List.filterMap_cons, hl, List.zipIdx_cons, List.find?_cons]
    by_cases h : l.sender ≠ s.senderLower ∨ l.nonce < s.nonce
    · have hskip : (l.sender == s.senderLower && decide (s.nonce ≤ l.nonce)) = false := by
        rcases h with h | h
        · simp [h]
        · simp [Nat.not_le.mpr h]
      simp only [hskip, scanListed, hl, ite_eq_left h]
      exact ih _ (fun x h => hx x (by simp [h]))
    · have he : l.sender = s.senderLower := by
        exact Decidable.byContradiction (fun hh => h (.inl hh))
      have hn := Nat.le_of_not_gt (fun hh => h (.inr hh))
      have hget : (l.sender == s.senderLower && decide (s.nonce ≤ l.nonce)) = true := by simp [he, hn]
      simp only [hget, Option.map_some]
      refine ⟨he, hn, d, hl, ?_⟩
      rw [scanListed, scanListed, hl]
      simp only [ite_eq_right h]

private theorem scan_block {d : JsonDoc} {b : FullBlock} (hb : readFullBlock d = .ok b)
    (s : LocateState) (hs : s.senderLower = s.env.sender.map lowerB) :
    match firstRelevant s.env s.nonce b with
    | none => scanListed s b.transactions 0 s.work = .next
    | some (j, l) => l.sender = s.senderLower ∧ s.nonce ≤ l.nonce ∧
        ∃ x, readListed x = some l ∧ scanListed s b.transactions 0 s.work = scanListed s [x] j s.work := by
  have h := scan_first s b.transactions 0 (full_listed hb)
  rw [hs] at h
  rw [hs]
  unfold firstRelevant
  exact h

private theorem locate_search {env : LocateEnv} {ans : List Answer} {x : LocateEnd}
    {qs : List Question} {w j n : Nat} {d : JsonDoc} {b : FullBlock} {first : Transaction.Checked}
    (hrun : locateRun env ans = .done x qs w)
    (hfirst : Transaction.check env.raw env.chainId env.sender20 (some env.expected) = .ok first)
    (hj : qs[j]? = some (.block (.num n) true)) (ha : ans[j]? = some (.result d)) (hb : readFullBlock d = .ok b) :
    ∃ s : LocateState, s.env = env ∧ s.senderLower = env.sender.map lowerB ∧ s.nonce = first.intent.nonce ∧
      ∀ v k, scanListed s b.transactions 0 s.work = .verdict v k → x = .verdict v ∧ qs.length = j + 1 := by
  let ok := fun (m : Move LocateState LocateEnd) => ∀ q s, m = .ask q s →
    s.env = env ∧ s.senderLower = env.sender.map lowerB ∧ s.nonce = first.intent.nonce ∧
      (q = .block (.num n) true → ∃ hi, s.stage = .search n hi)
  have next (s : LocateState) (he : s.env = env) (hl : s.senderLower = env.sender.map lowerB)
      (hn : s.nonce = first.intent.nonce) (cs : List Cand) : ok (nextCandidate s cs) := by
    cases cs <;> simp [ok, nextCandidate, he, hl, hn]
  have start : ok (locateStart env) := by
    simp only [locateStart, recover, hfirst]
    split
    · simp [ok]
    · exact next _ rfl rfl rfl _
  have step (s : LocateState) (he : s.env = env) (hl : s.senderLower = env.sender.map lowerB)
      (hn : s.nonce = first.intent.nonce) (a : Answer) : ok (locateStep s a) := by
    unfold locateStep
    repeat' first | exact next s he hl hn _ | split | dsimp only
    all_goals simp [ok, unavailableBy, he, hl, hn]
    all_goals intro h; rw [h]; exact ⟨_, rfl⟩
  generalize hm : locateStart env = m at start
  unfold locateRun at hrun
  rw [hm] at hrun
  clear hm
  induction j generalizing m ans qs with
  | zero =>
    cases ans with
    | nil => contradiction
    | cons a as =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst a
      cases m with
      | done =>
        simp [drive] at hrun
        rw [hrun.2.1] at hj; contradiction
      | refused => simp [drive] at hrun
      | ask q s =>
        rw [locate_cons] at hrun
        generalize hd0 : drive locateStep LocateState.work (locateStep s (.result d)) as [] = r at hrun
        have heq : q = .block (.num n) true := by
          cases r <;> simp [after] at hrun
          simpa [← hrun.2.1] using hj
        obtain ⟨he, hl, hn, hst⟩ := start q s rfl
        obtain ⟨hi, hs⟩ := hst heq
        refine ⟨s, he, hl, hn, ?_⟩
        intro v k hv
        have hd : drive locateStep LocateState.work (locateStep s (.result d)) as [] =
            .done (.verdict v) [] k := by
          simp [locateStep, hs, hb, hv, drive]
        subst r
        rw [hd] at hrun
        simp [after] at hrun
        exact ⟨hrun.1.symm, by simp [← hrun.2.1]⟩
  | succ j ih =>
    cases ans with
    | nil => contradiction
    | cons a as =>
      cases m with
      | done =>
        simp [drive] at hrun
        rw [hrun.2.1] at hj; contradiction
      | refused => simp [drive] at hrun
      | ask q s =>
        rw [locate_cons] at hrun
        generalize hd : drive locateStep LocateState.work (locateStep s a) as [] = r at hrun
        cases r <;> simp [after] at hrun
        obtain ⟨rfl, rfl, rfl⟩ := hrun
        obtain ⟨he, hl, hn, _⟩ := start q s rfl
        obtain ⟨s', he', hl', hn', h⟩ := ih hj ha _ hd (step s he hl hn a)
        refine ⟨s', he', hl', hn', fun v k hv => ?_⟩
        exact ⟨(h v k hv).1, by rw [List.length_cons, (h v k hv).2]⟩

theorem locate_listed {env : LocateEnv} {ans : List Answer} {x : LocateEnd} {qs : List Question} {w j n idx : Nat}
    {d : JsonDoc} {b : FullBlock} {l : Listed} {first : Transaction.Checked}
    (hrun : locateRun env ans = .done x qs w)
    (hfirst : Transaction.check env.raw env.chainId env.sender20 (some env.expected) = .ok first)
    (hj : qs[j]? = some (.block (.num n) true)) (ha : ans[j]? = some (.result d)) (hb : readFullBlock d = .ok b)
    (hl : firstRelevant env first.intent.nonce b = some (idx, l)) :
    (first.intent.nonce < l.nonce → x = .verdict ⟨.unavailable, .usedBeforeWindow⟩ ∧ qs.length = j + 1) ∧
    (l.nonce = first.intent.nonce → l.type ≠ 2 →
      x = .verdict ⟨.unavailable, .nonceUsedByUnreadableTransaction⟩ ∧ qs.length = j + 1) ∧
    (l.nonce = first.intent.nonce → l.type = 2 → l.signed = .malformed →
      x = .verdict ⟨.unavailable, .malformedAnswer⟩ ∧ qs.length = j + 1) ∧
    (∀ f, l.nonce = first.intent.nonce → l.type = 2 → l.signed = .tooLong f →
      x = .verdict ⟨.unavailable, .inconsistentView⟩ ∧ qs.length = j + 1) := by
  obtain ⟨s, he, hs, hn, stop⟩ := locate_search hrun hfirst hj ha hb
  have h := scan_block hb s (by rw [he, hs])
  rw [he, hn, hl] at h
  obtain ⟨hsend, hge, y, hy, hscan⟩ := h
  rw [scanListed, hy] at hscan
  have hskip : ¬(l.sender ≠ s.senderLower ∨ l.nonce < s.nonce) := by
    rw [hn]
    simp [hsend, Nat.not_lt.mpr hge]
  dsimp only at hscan
  rw [ite_eq_right hskip, hn] at hscan
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hgt
    exact stop _ s.work (by simpa [hgt] using hscan)
  · intro heq ht
    exact stop _ s.work (by simpa [heq, ht] using hscan)
  · intro heq ht hm
    exact stop _ s.work (by simpa [heq, ht, hm] using hscan)
  · intro f heq ht hf
    exact stop _ s.work (by simpa [heq, ht, hf] using hscan)

private theorem drive_last {σ α : Type} {step : σ → Answer → Move σ α} {work : σ → Nat}
    {m : Move σ α} {ans : List Answer} {x : α} {qs : List Question} {w : Nat}
    (h : drive step work m ans [] = .done x qs w)
    (P : List Question → Question → σ → Prop)
    (start : ∀ q s, m = .ask q s → P [] q s)
    (stepP : ∀ pre q s a q' s', P pre q s → ans[pre.length]? = some a → step s a = .ask q' s' →
      P (pre ++ [q]) q' s') :
    (∃ s, m = .done x s ∧ qs = []) ∨
    ∃ pre q s a t, qs = pre ++ [q] ∧ ans[pre.length]? = some a ∧ P pre q s ∧ step s a = .done x t := by
  suffices ∀ (as : List Answer) (pre : List Question) (m : Move σ α),
      ans.drop pre.length = as → (∀ q s, m = .ask q s → P pre q s) →
      drive step work m as pre.reverse = .done x qs w →
        (∃ s, m = .done x s ∧ qs = pre) ∨
        ∃ ps q s a t, qs = ps ++ [q] ∧ ans[ps.length]? = some a ∧ P ps q s ∧ step s a = .done x t by
    exact this ans [] m rfl start h
  intro as
  induction as with
  | nil =>
    intro pre m _ _ he
    cases m <;> simp [drive] at he
    exact .inl ⟨_, congrArg (fun y => Move.done y _) he.1, he.2.1.symm⟩
  | cons a as ih =>
    intro pre m ha hp he
    cases m with
    | refused => simp [drive] at he
    | done y s =>
      simp [drive] at he
      exact .inl ⟨s, congrArg (fun z => Move.done z s) he.1, he.2.1.symm⟩
    | ask q s =>
      have hq := hp q s rfl
      have h0 : ans[pre.length]? = some a := by
        rw [← Nat.add_zero pre.length, ← List.getElem?_drop, ha]; rfl
      have hd : ans.drop (pre ++ [q]).length = as := by
        simpa using congrArg (List.drop 1) ha
      rw [drive] at he
      have hh := ih (pre ++ [q]) (step s a) hd (fun _ _ => stepP _ _ _ _ _ _ hq h0)
        (by simpa using he)
      rcases hh with ⟨t, ht, hqs⟩ | hh
      · exact .inr ⟨pre, q, s, a, t, hqs, h0, hq, ht⟩
      · exact .inr hh

private theorem locate_last {env : LocateEnv} {ans : List Answer} {x : LocateEnd}
    {qs : List Question} {w : Nat} {first : Transaction.Checked}
    (h : locateRun env ans = .done x qs w)
    (hfirst : Transaction.check env.raw env.chainId env.sender20 (some env.expected) = .ok first) :
    ∃ pre q s a t, qs = pre ++ [q] ∧ ans[pre.length]? = some a ∧
      (s.env = env ∧ s.senderLower = env.sender.map lowerB ∧ s.nonce = first.intent.nonce ∧
        match s.stage with
        | .byReceipt c _ => q = .receipt c.hash
        | .byBlock c _ r => q = .block (.num r.blockNumber) false ∧
            ∃ j d, pre.length = j + 1 ∧ pre[j]? = some (.receipt c.hash) ∧
              ans[j]? = some (.result d) ∧ readReceipt d = .ok r
        | .search n _ => q = .block (.num n) true
        | .found c n bh _ time => q = .receipt c.hash ∧
            ∃ k d b, k < pre.length ∧ pre[k]? = some (.block (.num n) true) ∧
              ans[k]? = some (.result d) ∧ readFullBlock d = .ok b ∧ b.hash = bh ∧ b.timestamp = time
        | _ => True) ∧ locateStep s a = .done x t := by
  unfold locateRun at h
  have no (s : LocateState) (he : locateStart env = .done x s) : False := by
    simp only [locateStart, recover, hfirst] at he
    split at he <;> try contradiction
    unfold nextCandidate at he
    split at he <;> contradiction
  refine (drive_last h _ ?_ ?_).resolve_left (fun ⟨s, he, _⟩ => no s he)
  · intro q s he
    simp only [locateStart, recover, hfirst] at he
    split at he <;> try contradiction
    unfold nextCandidate at he
    split at he <;> cases he
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, trivial⟩
  · intro pre q s a q' s' hp ha hstep
    obtain ⟨he, hl, hn, hq⟩ := hp
    cases a with
    | result d =>
      simp only [locateStep] at hstep
      cases hs : s.stage <;> rw [hs] at hstep hq <;> dsimp only at hstep hq
      all_goals
        repeat' first | split at hstep | dsimp only at hstep
        all_goals try contradiction
        all_goals try (unfold nextCandidate at hstep; split at hstep)
        all_goals cases hstep
        all_goals refine ⟨he, hl, hn, ?_⟩
        all_goals first | rfl | trivial | skip
      · rename_i _ r hr
        exact ⟨rfl, pre.length, d, by simp, by rw [hq, List.getElem?_concat_length], ha, hr⟩
      · rename_i b hb _ _ _ _ _
        exact ⟨rfl, pre.length, d, b, by simp, by rw [hq, List.getElem?_concat_length], ha, hb, rfl, rfl⟩
    | _ => contradiction

theorem locate_found {env : LocateEnv} {ans : List Answer} {l : Located} {qs : List Question} {w : Nat}
    (h : locateRun env ans = .done (.found l) qs w) :
    ∃ j d rc, qs[j]? = some (.receipt l.txHash) ∧ ans[j]? = some (.result d) ∧ readReceipt d = .ok rc ∧
      rc.status = l.status ∧ rc.blockNumber = l.number ∧ rc.blockHash = l.blockHash ∧
      rc.transactionIndex = l.index ∧
      ((∃ d₂ b, qs[j + 1]? = some (.block (.num l.number) false) ∧ ans[j + 1]? = some (.result d₂) ∧
          readBlock d₂ = .ok b ∧ b.hash = l.blockHash ∧ b.timestamp = l.time ∧
          b.txAt l.index = some l.txHash ∧ qs.length = j + 2) ∨
       (∃ k d₂ b, k < j ∧ qs[k]? = some (.block (.num l.number) true) ∧ ans[k]? = some (.result d₂) ∧
          readFullBlock d₂ = .ok b ∧ b.hash = l.blockHash ∧ b.timestamp = l.time ∧ qs.length = j + 1)) := by
  cases hf : Transaction.check env.raw env.chainId env.sender20 (some env.expected) with
  | error err => cases err <;> simp [locateRun, locateStart, recover, hf, drive] at h
  | ok first =>
    obtain ⟨pre, q, s, a, t, rfl, ha, ⟨_, _, _, hp⟩, hstep⟩ := locate_last h hf
    cases a with
    | result d =>
      simp only [locateStep, unavailableBy] at hstep
      cases hs : s.stage with
      | byBlock c cs rc =>
        rw [hs] at hstep hp
        obtain ⟨rfl, j, d₁, hlen, hq, ha₁, hr⟩ := hp
        simp only at hstep
        split at hstep
        · cases hstep
        · cases hstep
        rename_i b hb
        split at hstep
        · rename_i ht
          cases hstep
          refine ⟨j, d₁, rc, ?_, ha₁, hr, rfl, rfl, rfl, rfl, .inl
            ⟨d, b, ?_, ?_, hb, ht.1, rfl, ht.2, ?_⟩⟩
          · rw [List.getElem?_append_left (by omega), hq]
          · rw [← hlen, List.getElem?_concat_length]
          · rw [← hlen, ha]
          · simp [hlen]
        · unfold nextCandidate at hstep; split at hstep <;> contradiction
      | found c n bh i time =>
        rw [hs] at hstep hp
        obtain ⟨rfl, k, d₂, b, hk, hq, ha₂, hb, hh, ht⟩ := hp
        simp only at hstep
        split at hstep <;> try solve | cases hstep
        rename_i rc hr
        split at hstep <;> try solve | cases hstep
        rename_i hc
        cases hstep
        exact ⟨pre.length, d, rc, List.getElem?_concat_length, ha, hr, rfl, hc.1, hc.2.1, hc.2.2,
          .inr ⟨k, d₂, b, hk, by rw [List.getElem?_append_left hk, hq], ha₂, hb, hh, ht, by simp⟩⟩
      | _ =>
        rw [hs] at hstep
        repeat' first | dsimp only at hstep | split at hstep | unfold nextCandidate at hstep
        all_goals cases hstep
    | _ => cases hstep

private theorem scan_verdict {s : LocateState} {d : JsonDoc} {b : FullBlock} {v : Verdict} {k : Nat}
    (hs : s.senderLower = s.env.sender.map lowerB) (hb : readFullBlock d = .ok b)
    (hz : scanListed s b.transactions 0 s.work = .verdict v k) :
    v.status = .unavailable ∨ (v = ⟨.invalid, .nonceUsedByOtherTransaction⟩ ∧
      ∃ idx l raw r, firstRelevant s.env s.nonce b = some (idx, l) ∧ l.nonce = s.nonce ∧
        l.type = 2 ∧ l.signed = .bytes raw ∧
        Transaction.check raw s.env.chainId s.env.sender20 (some s.env.expected) = .error (.reason r)) := by
  have h := scan_block hb s hs
  generalize firstRelevant s.env s.nonce b = y at h ⊢
  rcases y with _ | ⟨idx, l⟩
  · rw [hz] at h; contradiction
  obtain ⟨he, hn, x, hx, hscan⟩ := h
  rw [hscan, scanListed, hx] at hz
  simp only [he, ne_eq, not_true_eq_false, false_or, Nat.not_lt.mpr hn, ↓reduceIte] at hz
  split at hz
  · cases hz; exact .inl rfl
  rename_i hn'
  have heq := Nat.le_antisymm (Nat.le_of_not_gt hn') hn
  split at hz
  · cases hz; exact .inl rfl
  rename_i ht
  split at hz
  · cases hz; exact .inl rfl
  · cases hz; exact .inl rfl
  rename_i raw hr
  rw [recover] at hz
  cases hd : Transaction.decodeTx raw <;> rw [hd] at hz
  case error => cases hz; exact .inl rfl
  case ok p =>
    obtain ⟨f, who⟩ := p
    dsimp only at hz
    split at hz
    · cases hz; exact .inl rfl
    rw [recover] at hz
    cases hc : Transaction.check raw s.env.chainId s.env.sender20 (some s.env.expected) with
    | ok => rw [hc] at hz; cases hz
    | error e =>
      rw [hc] at hz
      cases e with
      | noReason => cases hz
      | reason r =>
        cases hz
        exact .inr ⟨rfl, idx, l, raw, r, rfl, heq, Decidable.byContradiction ht, hr, hc⟩

/-- **locate_invalid_only** ("invalid when the bytes or the chain's final
history prove the file wrong", checks.py:96-97). locate says `invalid` only for its first check's
refusal (before any question) or for `nonce_used_by_other_transaction`, when the rebuilt bytes of
the sender's first listed transaction at a nonce not below the first check's (`firstRelevant`),
at that nonce and of type 2, in the full block it read last, fail the local check with a reason;
it never says `inconsistent`. -/
theorem locate_invalid_only {env : LocateEnv} {ans : List Answer} {v : Verdict} {qs : List Question} {w : Nat}
    (hrun : locateRun env ans = .done (.verdict v) qs w) :
    statusIs v .inconsistent = false ∧
    (statusIs v .invalid = true →
      (qs = [] ∧ ∃ r, Transaction.check env.raw env.chainId env.sender20 (some env.expected) = .error (.reason r) ∧
        v.reason = localReason r) ∨
      (v.reason = .nonceUsedByOtherTransaction ∧ ∃ first j n d b idx l raw' r,
        Transaction.check env.raw env.chainId env.sender20 (some env.expected) = .ok first ∧
        qs.length = j + 1 ∧ qs[j]? = some (.block (.num n) true) ∧ ans[j]? = some (.result d) ∧
        readFullBlock d = .ok b ∧ firstRelevant env first.intent.nonce b = some (idx, l) ∧
        l.nonce = first.intent.nonce ∧ l.type = 2 ∧ l.signed = .bytes raw' ∧
        Transaction.check raw' env.chainId env.sender20 (some env.expected) = .error (.reason r))) := by
  by_cases hu : v.status = .unavailable
  · simp [statusIs, hu]
  cases hf : Transaction.check env.raw env.chainId env.sender20 (some env.expected) with
  | error err =>
    cases err with
    | noReason => simp [locateRun, locateStart, recover, hf, drive] at hrun
    | reason r =>
      rw [(locate_start env ans).1 r hf] at hrun
      cases hrun
      exact ⟨rfl, fun _ => .inl ⟨rfl, r, rfl, rfl⟩⟩
  | ok first =>
    obtain ⟨pre, q, s, a, t, rfl, ha, ⟨he, hl, hn, hp⟩, hstep⟩ := locate_last hrun hf
    cases a with
    | result d =>
      simp only [locateStep, unavailableBy] at hstep
      cases hs : s.stage with
      | search n hi =>
        rw [hs] at hstep hp
        dsimp only at hp hstep
        subst q
        split at hstep
        · cases hstep; exact (hu rfl).elim
        · cases hstep; exact (hu rfl).elim
        rename_i b hb
        split at hstep
        · split at hstep <;> cases hstep
          exact (hu rfl).elim
        · rename_i v' k hz
          cases hstep
          have hv := (scan_verdict (by rw [he, hl]) hb hz).resolve_left hu
          rw [he, hn] at hv
          obtain ⟨rfl, idx, l, raw, r, hr⟩ := hv
          refine ⟨rfl, fun _ => .inr ⟨rfl, first, pre.length, n, d, b, idx, l, raw, r,
            rfl, by simp, List.getElem?_concat_length, ha, hb, hr⟩⟩
        · contradiction
        · contradiction
      | _ =>
        rw [hs] at hstep
        repeat' first | dsimp only at hstep | split at hstep | unfold nextCandidate at hstep
        all_goals cases hstep
        all_goals exact (hu rfl).elim
    | _ => cases hstep; exact (hu rfl).elim

private theorem fresh_reason {env : FreshEnv} {ans : List Answer} {v : Verdict}
    {qs : List Question} {w : Nat} (h : freshCheckRun env ans = .done (.verdict v) qs w)
    (hu : statusIs v .unavailable = false) :
    v.reason = .signature ∨ (∃ r, v.reason = localReason r) ∨ v.reason = .contradictsFinalizedHistory := by
  rw [fresh_spec] at h
  unfold freshOf at h
  split at h
  · contradiction
  · cases h; exact .inr (.inl ⟨_, rfl⟩)
  split at h
  · cases h; exact .inl rfl
  split at h <;> try solve | cases h <;> simp [statusIs] at hu
  split at h <;> try solve | cases h <;> simp [statusIs] at hu
  have he := (SubRun.done.inj h).1
  exact .inr (.inr (by
    unfold freshTests at he
    repeat' split at he
    all_goals cases he
    all_goals first | rfl | simp [statusIs] at hu))

private theorem verdict_reason {k : PackageKind} {loc : Option Located} {v : Verdict} {fs : Facts}
    (h : (verdictReport k loc v fs).status = .invalid) :
    (verdictReport k loc v fs).reason = some .execution ∨
      (statusIs v .unavailable = false ∧ (verdictReport k loc v fs).reason = some v.reason) := by
  unfold verdictReport at h ⊢
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h
  · split at h <;> try contradiction
    left
    simp_all only [↓reduceIte, withFacts]
  split at h <;> try contradiction
  rename_i hu
  right
  exact ⟨Bool.eq_false_iff.mpr hu, by simp_all only [↓reduceIte, Bool.false_eq_true, withFacts]⟩

private theorem valid_reason {e : Evidence} {inc : Inclusion} {st : Option (List StatedTime)}
    {b : Block} {fs : Facts} {c : ChainReport}
    (h : validReport e inc st b fs = some c) (hi : c.status = .invalid) :
    c.reason = some .blockTime ∨ c.reason = some .senderNotInSignerHistory := by
  unfold validReport at h
  dsimp only at h
  repeat' split at h
  all_goals cases h
  all_goals first | contradiction | exact .inl rfl | exact .inr rfl

/-- **verify_invalid_only**. A chain result is `invalid` only for one of
these reasons: `sender_not_in_signer_history`, `signature`, `network`, `payload`, `intent`,
`block_time`, `contradicts_finalized_history`, `execution`, `nonce_used_by_other_transaction`
(never `not_located`, `used_before_window`, `nonce_used_by_unreadable_transaction`,
`not_in_final_history`, `pruned`, ...); each with its fact by `verify_spec`, `fresh_spec` and
`locate_invalid_only`. -/
theorem verify_invalid_only {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {r : Report} {qs : List Question} {w : Nat}
    (h : verifyRun e doc st back ahead now ans = .done r qs w) (hi : r.chain.status = .invalid) :
    r.chain.reason ∈ [some .senderNotInSignerHistory, some .signature, some .network, some .payload, some .intent,
      some .blockTime, some .contradictsFinalizedHistory, some .execution, some .nonceUsedByOtherTransaction] := by
  let rs : List (Option ChainReason) :=
    [some .senderNotInSignerHistory, some .signature, some .network, some .payload, some .intent,
      some .blockTime, some .contradictsFinalizedHistory, some .execution, some .nonceUsedByOtherTransaction]
  change r.chain.reason ∈ rs
  have hl (why : TxReason) : some (localReason why) ∈ rs := by
    cases why <;> simp [rs, localReason]
  have verdict (loc v fs) (hv : statusIs v .unavailable = false → some v.reason ∈ rs)
      (hs : (verdictReport e.kind loc v fs).status = .invalid) :
      (verdictReport e.kind loc v fs).reason ∈ rs := by
    rcases verdict_reason hs with he | ⟨hu, he⟩
    · simp [he, rs]
    · rw [he]; exact hv hu
  have fresh (inc loc env fs ps k)
      (hr : freshStage e inc st loc env fs ps k ans doc = .done r qs w) : r.chain.reason ∈ rs := by
    unfold freshStage at hr
    split at hr <;> try contradiction
    · rename_i v _ _ hv
      cases hr
      apply verdict loc v fs _ hi
      intro hu
      rcases fresh_reason hv hu with he | ⟨why, he⟩ | he
      · simp [rs, he]
      · rw [he]; exact hl why
      · simp [rs, he]
    · split at hr <;> try contradiction
      rename_i c hc
      cases hr
      change c.reason ∈ rs
      rcases valid_reason hc hi with he | he <;> simp [he, rs]
  rw [machine_verify] at h
  unfold verifyOf at h
  split at h
  · split at h
    · cases h; contradiction
    split at h
    · cases h; simp [reportOf, bare, rs]
    split at h <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    · cases h; contradiction
    · cases h; contradiction
    split at h
    · split at h
      · cases h; simp [reportOf, withFacts, rs]
      split at h <;> try contradiction
      split at h <;> try contradiction
      · rename_i v ps k hv
        cases h
        apply verdict none v _ _ hi
        intro hu
        obtain ⟨hne, hinvalid⟩ := locate_invalid_only hv
        have hv' : statusIs v .invalid = true := by
          cases hs : v.status <;> simp [statusIs, hs] at hu hne ⊢
        rcases hinvalid hv' with ⟨_, why, _, he⟩ | ⟨he, _⟩
        · rw [he]; exact hl why
        · simp [rs, he]
      · exact fresh _ _ _ _ _ _ h
    · exact fresh _ _ _ _ _ _ h
  · cases h; contradiction

/-- **verify_complete** (a statement that a run is ever `valid`). Final
evidence with no signer history: verify's identity check passed, fresh_check held to the file's
block passed with `blk`, and the file states `blk`'s time: the chain result is `valid` and
final, dated by `blk`, and the run asked exactly those questions. -/
theorem verify_complete {e : Evidence} {doc : Option Document} {back ahead : Nat} {now : Moment}
    {ans : List Answer} {w₀ w₁ cid n i : Nat} {t : SignedTx} {inc : Inclusion} {raw s20 pl : List UInt8}
    {blk : Block} {qs₀ qs₁ : List Question}
    (hk : e.kind = .evidence) (hp : Prepared e none t inc cid raw n i) (hs : senderBytes t = some s20)
    (hpl : payload e.commitment = .ok pl)
    (hid : identityRun cid e.network.genesisHash ans = .done .pass qs₀ w₀)
    (hf : freshCheckRun (freshEnvOf e cid s20 pl raw t.hash n inc.blockHash i) (ans.drop qs₀.length) =
      .done (.valid blk) qs₁ w₁)
    (htime : isAwareAt inc.blockTime (blk.timestamp * 1000000 : Nat) = true) :
    ∃ r, verifyRun e doc none back ahead now ans = .done r (qs₀ ++ qs₁) (w₀ + w₁) ∧ r.chain.status = .valid ∧
      r.chain.finality = .finalized ∧ r.chain.recordedTime = some (blk.timestamp * 1000000) ∧ r.evidenceReady = true := by
  obtain ⟨ht, hi, hm, _, hc, hr, hn, hj⟩ := hp
  have hmatch : matchesB e = true := by
    unfold Matches at hm
    simp [matchesB, hm]
  rw [machine_verify]
  simp only [verifyOf, ht, hi, hmatch, Bool.true_eq_false, Option.any_none, Bool.false_eq_true,
    ↓reduceIte, hc, hr, hn, hj, hs, hpl, hid, hk, freshStage, hf,
    validReport, htime]
  exact ⟨_, rfl, rfl, rfl, rfl, by simp [reportOf, hk]⟩

private theorem hex_length (cs : List Nat) : (hexBytesOf cs).length = cs.length / 2 := by
  induction cs using hexBytesOf.induct with
  | case1 a b cs ih => rw [hexBytesOf, List.length_cons, ih, List.length_cons, List.length_cons]; omega
  | case2 cs h =>
    match cs with
    | [] | [_] => simp [hexBytesOf]
    | a :: b :: t => exact (h a b t rfl).elim

private theorem hash_length {v : Json} {bs} (e : hash32Of v = some bs) : bs.length = 32 := by
  cases v <;> simp only [hash32Of] at e <;> try contradiction
  split at e <;> try contradiction
  split at e <;> try contradiction
  next h => cases e; rw [hex_length, h.1]

private theorem address_length {v : Json} {a} (e : addressOf v = some a) :
    (addressBytes a).length = 20 := by
  cases v <;> simp only [addressOf] at e <;> try contradiction
  split at e <;> try contradiction
  split at e <;> try contradiction
  next h => cases e; simp [addressBytes, hex_length, h.1]

private theorem rlp_bytes_bound (bs : List UInt8) : bs.length ≤ (Rlp.encode (.bytes bs)).length := by
  rw [Rlp.encode]
  unfold Rlp.encodeBytes
  split
  · split <;> simp
  · simp

private theorem rlp_list_bound (xs : List Rlp.Item) :
    (xs.map (fun i => (Rlp.encode i).length)).sum ≤ (Rlp.encode (.list xs)).length := by
  have join (ps : List (List UInt8)) (acc : List UInt8) :
      (Rlp.joinPieces ps acc).length = (ps.map List.length).sum + acc.length := by
    induction ps generalizing acc with
    | nil => simp [Rlp.joinPieces]
    | cons p ps ih => simp [Rlp.joinPieces, ih]; omega
  have aux (is : List Rlp.Item) (acc : List (List UInt8)) :
      (Rlp.encodeItems is acc).length =
      (is.map (fun i => (Rlp.encode i).length)).sum + (acc.map List.length).sum := by
    induction is generalizing acc with
    | nil => simp [Rlp.encodeItems, join]
    | cons i is ih => rw [Rlp.encodeItems, ih]; simp; omega
  rw [Rlp.encode, List.length_append, aux]
  simp

private theorem keys_items (ks : List (List UInt8)) (acc : List Rlp.Item) :
    Transaction.keysToItems ks acc = acc.reverse ++ ks.map Rlp.Item.bytes := by
  induction ks generalizing acc <;> simp_all [Transaction.keysToItems]

private theorem input_length {d : JsonDoc} {v : Json} (h : Holds d v) :
    dataLength d = (dataOf v).map List.length := by
  have aux (cs : List Nat) (k : Nat) :
      cs.foldlM dataStep (k+2) =
        if (cs.map lowerC).all isHexLower then some (k + cs.length + 2) else none := by
    induction cs generalizing k with
    | nil => simp
    | cons c cs ih =>
      rw [List.foldlM_cons]
      have e : dataStep (k+2) c =
          if isHexLower (lowerC c) then some (k+1+2) else none := by
        simp [dataStep, show lowerCode = lowerC from rfl, show isHexCode = isHexLower from rfl]
      rw [e]
      split <;> rename_i he <;> simp [he, ih, Nat.add_comm 1, Nat.add_assoc]
  unfold dataLength
  rw [slice_foldStr h]
  cases v <;> try rfl
  rename_i cs
  cases cs with
  | nil => rfl
  | cons c cs =>
    cases cs with
    | nil =>
      by_cases hc : lowerC c = 48 <;>
        simp [strOf, dataStep, show lowerCode = lowerC from rfl, hc, dataOf]
    | cons x cs =>
      have ht := aux cs 0
      simp only [Nat.zero_add] at ht
      have e : dataStep 0 c = if lowerC c = 48 then some 1 else none := rfl
      have e' : dataStep 1 x = if lowerC x = 120 then some 2 else none := rfl
      by_cases hc : lowerC c = 48 <;> by_cases hx : lowerC x = 120 <;>
        simp [strOf, dataOf, e, e', hc, hx, ht, hex_length] <;> grind

private theorem keys_array {d : JsonDoc} {xs} (h : Holds d (.arr xs)) (n : Nat) :
    d.mapItems hash32 = optAll (xs.map hash32Of) ∧
    d.foldItems (fun m x => if (hash32 x).isSome then some (m+1) else none) n =
      (optAll (xs.map hash32Of)).map (fun ks => n + ks.length) ∧
    ∀ ks, optAll (xs.map hash32Of) = some ks →
      32 * ks.length ≤ ((ks.map Rlp.Item.bytes).map (fun i => (Rlp.encode i).length)).sum := by
  obtain ⟨ps,rfl,hrel,hf,hm⟩ := slice_mapItems h
  rw [hm,hf]
  clear hf hm h
  induction ps generalizing n with
  | nil => simp [optAll]
  | cons p ps ih =>
    obtain ⟨hp,ht⟩ := List.forall_mem_cons.mp hrel
    obtain ⟨ha,hb,hc⟩ := ih (n+1) ht
    cases e : hash32Of p.2 with
    | none => simp [X14_hash32 hp, e, optAll]
    | some bs =>
      have hl := hash_length e
      simp only [List.map_cons, X14_hash32 hp, e, optAll, ha, List.foldlM_cons,
        Option.isSome_some, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, hb]
      cases eq : optAll ((ps.map Prod.snd).map hash32Of) with
      | none => simp
      | some ks =>
        have := hc ks eq
        have := rlp_bytes_bound bs
        simp [-List.map_map]
        omega

private theorem storage_keys {d : JsonDoc} {v : Json} (h : Holds d v) :
    Chain.storageKeysOf d = Spec.storageKeysOf v ∧
    storageKeysCount d = (Spec.storageKeysOf v).map List.length ∧
    ∀ ks, Spec.storageKeysOf v = some ks →
      32 * ks.length ≤ (Rlp.encode (.list (ks.map .bytes))).length := by
  obtain ⟨hs,ha,ho,hr⟩ := slice_kinds h
  clear hr
  cases v <;> simp only [Chain.storageKeysOf, storageKeysCount, hs, ha, ho, strOf,
    Option.isSome, Bool.false_eq_true, ↓reduceIte]
  case arr xs =>
    obtain ⟨h₁,h₂,h₃⟩ := keys_array h 0
    simp only [Nat.zero_add] at h₂
    exact ⟨h₁,h₂,fun ks e => Nat.le_trans (h₃ ks e) (rlp_list_bound _)⟩
  case str cs =>
    rw [slice_strEq h]
    cases cs <;> simp [isStr, Spec.storageKeysOf]
  case obj xs =>
    obtain ⟨ps,rfl,_,hm⟩ := member_slices h
    rw [hm]
    cases ps <;> simp [Spec.storageKeysOf]
  all_goals simp [Spec.storageKeysOf]

private theorem access_entry {d : JsonDoc} {v : Json} (h : Holds d v) :
    Spec.accessEntryOf v = (Chain.accessEntryOf d).map (fun a =>
      .list [.bytes a.address, .list (a.storageKeys.map .bytes)]) ∧
    (∀ st, accessCountStep st d = (Chain.accessEntryOf d).map
      (fun a => (st.1 + 1, st.2 + a.storageKeys.length))) ∧
    ∀ a, Chain.accessEntryOf d = some a →
      20 + 32 * a.storageKeys.length ≤
        (Rlp.encode (.list [.bytes a.address, .list (a.storageKeys.map .bytes)])).length := by
  cases v <;> simp only [Chain.accessEntryOf, accessCountStep, (slice_kinds h).2.2.1,
    Bool.false_eq_true, ↓reduceIte, Spec.accessEntryOf]
  case obj kvs =>
    unfold addressAt
    have ha := chain_field h kAddress "address" (by decide) (by decide)
    have hk := chain_field h kStorageKeys "storageKeys" (by decide) (by decide)
    generalize d.field kAddress = a, (Json.obj kvs).field (codesOf "address") = x at ha ⊢
    generalize d.field kStorageKeys = b, (Json.obj kvs).field (codesOf "storageKeys") = y at hk ⊢
    cases ha with
    | none => simp
    | some hx =>
      cases hk with
      | none => simp
      | some hy =>
        obtain ⟨e₁,e₂,hb⟩ := storage_keys hy
        simp only [Option.bind_some, e₁, e₂, hex_bytes, X14_address hx]
        rename_i _ x _ y
        cases ea : addressOf x with
        | none => simp
        | some ad =>
          cases ek : Spec.storageKeysOf y with
          | none => simp
          | some ks =>
            refine ⟨rfl,fun _ => rfl,?_⟩
            intro a he
            cases he
            have h₁ := address_length ea
            have h₂ := rlp_bytes_bound (addressBytes ad)
            have h₃ := hb ks ek
            apply Nat.le_trans _ (rlp_list_bound _)
            change 20 + 32 * ks.length ≤ (Rlp.encode (.bytes (addressBytes ad))).length +
              ((Rlp.encode (.list (ks.map .bytes))).length + 0)
            omega
  all_goals simp

private theorem access_array {d : JsonDoc} {xs} (h : Holds d (.arr xs)) :
    (d.foldItems accessCountStep (0,0) = none ∧ optAll (xs.map Spec.accessEntryOf) = none) ∨
    ∃ al acc ne nk, d.foldItems accessCountStep (0,0) = some (ne,nk) ∧
      d.mapItems Chain.accessEntryOf = some al ∧ optAll (xs.map Spec.accessEntryOf) = some acc ∧
      Transaction.accessListItem al = .list acc ∧
      20 * ne + 32 * nk ≤ (Rlp.encode (.list acc)).length := by
  obtain ⟨ps,rfl,hrel,hf,hm⟩ := slice_mapItems h
  rw [hf,hm]
  clear hf hm h
  suffices (∀ st, ps.foldlM (fun s p => accessCountStep s p.1) st = none) ∧
        optAll ((ps.map Prod.snd).map Spec.accessEntryOf) = none ∨
      ∃ al acc ne nk, (∀ st, ps.foldlM (fun s p => accessCountStep s p.1) st =
          some (st.1 + ne, st.2 + nk)) ∧
        optAll (ps.map (fun p => Chain.accessEntryOf p.1)) = some al ∧
        optAll ((ps.map Prod.snd).map Spec.accessEntryOf) = some acc ∧
        (∀ pre, Transaction.entriesToItems al pre = pre.reverse ++ acc) ∧
        20 * ne + 32 * nk ≤ (acc.map (fun i => (Rlp.encode i).length)).sum by
    rcases this with ⟨hf,hs⟩ | ⟨al,acc,ne,nk,hf,hm,hs,he,hb⟩
    · exact .inl ⟨hf _,hs⟩
    · exact .inr ⟨al,acc,ne,nk,by simpa using hf (0,0),hm,hs,
        by rw [Transaction.accessListItem, he]; rfl, Nat.le_trans hb (rlp_list_bound _)⟩
  induction ps with
  | nil => exact .inr ⟨[],[],0,0,fun _ => rfl,rfl,rfl,by simp [Transaction.entriesToItems],by simp⟩
  | cons p ps ih =>
    obtain ⟨hp,ht⟩ := List.forall_mem_cons.mp hrel
    obtain ⟨e₁,e₂,hb⟩ := access_entry hp
    cases ea : Chain.accessEntryOf p.1 with
    | none => left; simp [e₁,e₂,ea,optAll]
    | some a =>
      rcases ih ht with ⟨hf,hs⟩ | ⟨al,acc,ne,nk,hf,hm,hs,he,hb'⟩
      · left; simp [-List.map_map,e₁,e₂,ea,hf,hs,optAll]
      · refine .inr ⟨a :: al, .list [.bytes a.address, .list (a.storageKeys.map .bytes)] :: acc,
          1 + ne, a.storageKeys.length + nk, ?_, ?_, ?_, ?_, ?_⟩
        · simp [e₂,ea,hf,Nat.add_assoc]
        · simp [ea,optAll,hm]
        · simp [-List.map_map,e₁,ea,optAll,hs]
        · intro pre
          rw [Transaction.entriesToItems, he, keys_items, List.reverse_cons, List.append_assoc]
          rfl
        · have := hb a ea
          rw [List.map_cons, List.sum_cons]
          omega

private theorem signed_finish (l : Listed) (cid tip fee gas : Nat) (to : List UInt8)
    (val : Nat) (inp al : JsonDoc) (y r s ne nk : Nat) (dat : List UInt8)
    (es : List Transaction.AccessEntry) (acc : List Rlp.Item)
    (shape : listedShape l =
      some (⟨cid,l.nonce,tip,fee,gas,addressBytes to,val,inp,al,y,r,s⟩,dat.length,ne,nk))
    (hd : data inp = some dat) (he : al.mapItems Chain.accessEntryOf = some es)
    (ha : Transaction.accessListItem es = .list acc)
    (hb : 20 * ne + 32 * nk ≤ (Rlp.encode (.list acc)).length) :
    signedView l.signed =
      if r = 0 ∨ s = 0 then .malformed else
      let raw := 2 :: Rlp.encode (.list [natItem cid, natItem l.nonce, natItem tip, natItem fee,
        natItem gas, .bytes (addressBytes to), natItem val, .bytes dat, .list acc,
        natItem y, natItem r, natItem s])
      if 512 < raw.length then .tooLong
      else if Keccak.keccak256 raw = l.hash then .bytes raw else .malformed := by
  let items := [natItem cid, natItem l.nonce, natItem tip, natItem fee, natItem gas,
    Rlp.Item.bytes (addressBytes to), natItem val, .bytes dat, .list acc, natItem y, natItem r, natItem s]
  have lower : 1 + dat.length + 20 * ne + 32 * nk ≤ (2 :: Rlp.encode (.list items)).length := by
    have := rlp_bytes_bound dat
    have hl := rlp_list_bound items
    simp only [items, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at hl
    unfold items
    rw [List.length_cons]
    omega
  rw [Listed.signed, shape]
  by_cases hz : r = 0 ∨ s = 0
  · simp only [hz, ↓reduceIte, signedView]
  simp only [hz, ↓reduceIte, listedTxFields, hd, he, Transaction.itemOfTx, ha]
  have finish (raw : List UInt8) (f : ListedFields) (n : Nat) (le : n ≤ raw.length) :
      signedView (if 512 < n then .tooLong f else if 512 < raw.length then .tooLong f
        else if Keccak.keccak256 raw = l.hash then .bytes raw else .malformed) =
      (if 512 < raw.length then .tooLong
        else if Keccak.keccak256 raw = l.hash then .bytes raw else .malformed) := by
    by_cases big : 512 < n
    · simp [big, Nat.lt_of_lt_of_le big le, signedView]
    · rw [ite_eq_right big]; split <;> first | rfl | split <;> rfl
  exact finish _ _ _ lower

private theorem parity_field {d : JsonDoc} {kvs} (h : Holds d (.obj kvs)) :
    ((match d.field kYParity with
      | some y => if y.isNull then d.field kV else some y
      | none => d.field kV).bind quantity) = quantityOf (yParityOf (.obj kvs)) := by
  have hr := chain_field h kYParity "yParity" (by decide) (by decide)
  have hv := chain_at h X14_quantity rfl kV "v" (by decide) (by decide)
  unfold yParityOf
  generalize d.field kYParity = a, (Json.obj kvs).field (codesOf "yParity") = b at hr ⊢
  cases hr with
  | none => exact hv
  | some hx =>
    rename_i _ x
    cases x <;> simp only [(slice_kinds hx).2.2.2.1, Bool.false_eq_true, ↓reduceIte,
      Option.bind_some] <;> first | exact hv | exact X14_quantity hx

private theorem listed_origin {d : JsonDoc} {v : Json} {l : Listed} (h : Holds d v)
    (hl : readListed d = some l) : d = l.doc ∧ ∃ kvs, v = .obj kvs := by
  unfold readListed at hl
  split at hl <;> try contradiction
  next ho =>
    refine ⟨?_,(doc_isObject h).mp ho⟩
    split at hl <;> dsimp only at hl <;> split at hl <;> cases hl
    all_goals rfl

theorem signed_spec {d : JsonDoc} {v : Json} {l : Listed} (h : Holds d v) (hl : readListed d = some l) :
    signedView l.signed = signedOf v l.hash l.nonce l.type := by
  obtain ⟨rfl', kvs, rfl⟩ := listed_origin h hl
  subst d
  clear hl
  have hs := listedShape.eq_def l
  by_cases ty : l.type ≠ 2
  · rw [signedOf, ite_eq_left ty]
    rw [Listed.signed, hs, ite_eq_left ty]
    all_goals rfl
  rw [signedOf, ite_eq_right ty]
  simp only [ty, ↓reduceIte] at hs
  have ha := chain_field h kAccessList "accessList" (by decide) (by decide)
  generalize l.doc.field kAccessList = a,
    (Json.obj kvs).field (codesOf "accessList") = x at ha hs ⊢
  cases ha with
  | none => rw [Listed.signed,hs]; rfl
  | some hx =>
    rename_i al x
    cases x
    case arr xs =>
      dsimp only at hs ⊢
      rcases access_array hx with ⟨hf,hbad⟩ | ⟨es,acc,ne,nk,hf,he,hok,ha,hb⟩
      · rw [hf] at hs
        rw [Listed.signed, hs, hbad]
        rfl
      rw [hok]
      rw [hf] at hs
      have hi := chain_field h kInput "input" (by decide) (by decide)
      have ein : dataOf (get (.obj kvs) "input") =
          ((Json.obj kvs).field (codesOf "input")).bind dataOf := by
        unfold Spec.get
        cases (Json.obj kvs).field (codesOf "input") <;> rfl
      rw [ein]
      generalize l.doc.field kInput = i, (Json.obj kvs).field (codesOf "input") = z at hi hs ⊢
      cases hi with
      | none =>
        rw [Listed.signed, hs]
        simp only [Option.bind_none]
        split <;> first | rfl | contradiction
      | some hz =>
        rename_i inp z
        dsimp only at hs
        unfold quantityAt addressAt at hs
        rw [chain_at h X14_quantity rfl kChainId "chainId" (by decide) (by decide),
          chain_at h X14_quantity rfl kMaxPriorityFeePerGas "maxPriorityFeePerGas" (by decide) (by decide),
          chain_at h X14_quantity rfl kMaxFeePerGas "maxFeePerGas" (by decide) (by decide),
          chain_at h X14_quantity rfl kGas "gas" (by decide) (by decide),
          chain_at h X14_address rfl kTo "to" (by decide) (by decide),
          chain_at h X14_quantity rfl kValue "value" (by decide) (by decide),
          input_length hz,
          chain_at h X14_quantity rfl kR "r" (by decide) (by decide),
          chain_at h X14_quantity rfl kS "s" (by decide) (by decide)] at hs
        conv at hs =>
          rhs
          arg 9
          tactic => exact parity_field h
        have hd := X14_data hz
        simp only [Option.bind_some]
        generalize quantityOf (get _ "chainId") = cid, quantityOf (get _ "maxPriorityFeePerGas") = tip,
          quantityOf (get _ "maxFeePerGas") = fee, quantityOf (get _ "gas") = gas,
          addressOf (get _ "to") = to, quantityOf (get _ "value") = val, dataOf z = dat,
          quantityOf (yParityOf _) = y, quantityOf (get _ "r") = r, quantityOf (get _ "s") = s at hs hd ⊢
        cases cid <;> try (rw [Listed.signed,hs]; rfl)
        cases tip <;> try (rw [Listed.signed,hs]; rfl)
        cases fee <;> try (rw [Listed.signed,hs]; rfl)
        cases gas <;> try (rw [Listed.signed,hs]; rfl)
        cases to <;> try (rw [Listed.signed,hs]; rfl)
        cases val <;> try (rw [Listed.signed,hs]; rfl)
        cases dat <;> try (rw [Listed.signed,hs]; rfl)
        cases y <;> try (rw [Listed.signed,hs]; rfl)
        cases r <;> try (rw [Listed.signed,hs]; rfl)
        cases s <;> try (rw [Listed.signed,hs]; rfl)
        simp only [Option.map_some,hex_bytes] at hs
        exact signed_finish l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hd he ha hb
    all_goals
      have hn : al.isArray = false := (slice_kinds hx).2.1
      unfold JsonDoc.isArray at hn
      simp only [JsonDoc.foldItems, hn, Bool.false_eq_true, ↓reduceIte] at hs
      rw [Listed.signed,hs]
      rfl

/-- **drive_done_length** . A sub-run that ends consumed an answer for every
question it asked, so `zip` with the answers loses no question. -/
theorem drive_done_length {σ α : Type} {step : σ → Answer → Move σ α} {work : σ → Nat} {m : Move σ α}
    {as : List Answer} {x : α} {qs : List Question} {w : Nat}
    (h : drive step work m as [] = .done x qs w) : qs.length ≤ as.length := by
  suffices ∀ (acc : List Question), drive step work m as acc = .done x qs w →
      qs.length ≤ acc.length + as.length by
    simpa using this [] h
  clear h
  induction as generalizing m with
  | nil =>
    intro acc h
    cases m <;> simp [drive] at h
    simp [← h.2.1]
  | cons a as ih =>
    intro acc h
    cases m with
    | ask q s =>
      rw [drive] at h
      have := ih (m := step s a) (q :: acc) h
      simp only [List.length_cons] at *
      omega
    | done =>
      simp [drive] at h
      simp [← h.2.1]
    | refused => contradiction

private theorem cli_valid {i : Inputs} {a : Args} {evs : List Event} {acts : List (Action × Event)}
    {j : JsonDoc} {doc : Option Document} {sj : Option JsonDoc} {e : Evidence}
    {st : Option (List StatedTime)}
    (ha : parseArgs i.argv = .args a) (hf : FilesOk a evs acts j doc sj)
    (he : validateEvidence j = .ok e) (hst : StartsOk e sj st) (tail : List Event) :
    let m := beginVerify i a e doc st
    run i (evs ++ tail) = runFrom m.1 m.2 tail ∧
    trace i (evs ++ tail) = acts ++ traceFrom m.1 m.2 tail := by
  have hv : validateThen i a j doc sj = beginVerify i a e doc st := by
    unfold validateThen
    rw [he]
    cases sj <;> cases ht : e.transaction <;> simp [StartsOk, ht] at hst ⊢ <;> rw [hst]
  simpa only [hv] using cli_files ha hf tail

private theorem cli_refusal (i : Inputs) (u : List UInt8) (e : Evidence)
    (m : Move VerifyState Report) (ans : List Answer) (acc qs : List Question)
    (why : Refusal) (w : Nat)
    (h : drive verifyStep VerifyState.work m ans acc = .refused why qs w) :
    let p := verifyMove i u e m
    ∃ rest : List Question, qs = acc.reverse ++ rest ∧
      (∀ q v, m = .ask q v → rest ≠ []) ∧
      runFrom p.1 p.2 (ans.map .answer) = some (.refused why) ∧
      traceFrom p.1 p.2 (ans.map .answer) =
        (rest.zip ans).map (fun qa => (.ask u qa.1, .answer qa.2)) := by
  induction ans generalizing m acc with
  | nil =>
    cases m <;> simp [drive] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨[], by simp, by simp, rfl, rfl⟩
  | cons a ans ih =>
    cases m with
    | done => simp [drive] at h
    | refused =>
      simp [drive] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨[], by simp, by simp, rfl, rfl⟩
    | ask q v =>
      rw [drive] at h
      obtain ⟨rest,hr,_,hend,htr⟩ := ih _ _ h
      refine ⟨q :: rest, by simp [hr], by simp, ?_, ?_⟩
      · simpa only [List.map_cons, verifyMove, runFrom, step] using hend
      · simpa only [List.map_cons, verifyMove, cli_trace_cons, step, List.zip_cons_cons,
          List.cons.injEq, true_and] using htr

/-- **run_refused**. A verify run that is refused ends the command refused at
the same point, with the same trace and nothing printed on stdout. -/
theorem run_refused {i : Inputs} {a : Args} {evs : List Event} {acts : List (Action × Event)}
    {j : JsonDoc} {doc : Option Document} {sj : Option JsonDoc} {e : Evidence}
    {st : Option (List StatedTime)} {ans : List Answer} {why : Refusal} {qs : List Question} {w : Nat}
    (hargs : parseArgs i.argv = .args a) (hf : FilesOk a evs acts j doc sj)
    (hev : validateEvidence j = .ok e) (hst : StartsOk e sj st)
    (hurl : qs ≠ [] → rpcClass a.rpc = .ask)
    (hv : verifyRun e doc st a.back a.ahead i.now ans = .refused why qs w) :
    run i (evs ++ ans.map .answer) = some (.refused why) ∧
    trace i (evs ++ ans.map .answer) = acts ++ (qs.zip ans).map (fun qa => (.ask a.rpc qa.1, .answer qa.2)) ∧
    (render (.refused why)).stdout = [] := by
  obtain ⟨hr,ht⟩ := cli_valid hargs hf hev hst (ans.map .answer)
  unfold verifyRun at hv
  obtain ⟨rest,hqs,hn,he,ht'⟩ := cli_refusal i a.rpc e _ _ _ _ _ _ hv
  simp only [List.reverse_nil, List.nil_append] at hqs
  subst rest
  have hm : beginVerify i a e doc st =
      verifyMove i a.rpc e (verifyStart e doc st a.back a.ahead i.now) := by
    unfold beginVerify
    cases h : verifyStart e doc st a.back a.ahead i.now with
    | ask q v => simp only [hurl (hn q v h), verifyMove]
    | _ => rfl
  rw [hm] at hr ht
  exact ⟨hr.trans he, ht.trans (congrArg (acts ++ ·) ht'), rfl⟩

/-- **run_rpc** (revisions 4 and 5). When verify's first question is due: an `--rpc`
value of the refused class ends the run refused (`rpc_url`) with no question asked; one of the
unreachable class is answered `unreachable` by the core itself, with no question asked, and the
run ends as verify does on that one answer. -/
theorem run_rpc {i : Inputs} {a : Args} {evs : List Event} {acts : List (Action × Event)}
    {j : JsonDoc} {doc : Option Document} {sj : Option JsonDoc} {e : Evidence}
    {st : Option (List StatedTime)} {q : Question} {w : Nat}
    (hargs : parseArgs i.argv = .args a) (hf : FilesOk a evs acts j doc sj)
    (hev : validateEvidence j = .ok e) (hst : StartsOk e sj st)
    (hdue : verifyRun e doc st a.back a.ahead i.now [] = .starved [q] w) :
    (rpcClass a.rpc = .refuse → run i evs = some (.refused .rpcUrl) ∧ trace i evs = acts) ∧
    (∀ r qs w', rpcClass a.rpc = .unreachable →
      verifyRun e doc st a.back a.ahead i.now [.unreachable] = .done r qs w' →
      Ending.printsThenRefuses e r = false →
      run i evs = some (.result e r) ∧ trace i evs = acts) := by
  have hv := cli_valid hargs hf hev hst []
  simp only [List.append_nil, beginVerify] at hv
  unfold verifyRun at hdue
  cases hm : verifyStart e doc st a.back a.ahead i.now <;> rw [hm,drive] at hdue <;> try contradiction
  rename_i q' v
  constructor
  · intro hc
    simpa [hm, hc, finishWith, runFrom, traceFrom, traceAcc] using hv
  · intro r qs w' hc hd hn
    rw [verifyRun, hm, drive] at hd
    cases hs : verifyStep v .unreachable <;> rw [hs,drive] at hd <;> try contradiction
    cases hd
    simpa [hm, hc, hs, finishWith, resultEnding, hn, runFrom, traceFrom, traceAcc] using hv

/-- **run_asks**. Every question the command asks
goes to the `--rpc` value as given, and only for a value of the ask class. Source:
independent.py:147, 176. -/
theorem run_asks {i : Inputs} {a : Args} {evs : List Event} (hargs : parseArgs i.argv = .args a) :
    ∀ u q ev, (Action.ask u q, ev) ∈ trace i evs → u = a.rpc ∧ rpcClass u = .ask := by
  exact (cli_command a.rpc (i := i) (k := i) hargs hargs rfl rfl evs).2

/-- **run_result_files** . With the ask class, a result the
run ends with is verify's on the evidence validated from the file, the document and signer
history read from the files, the parsed window, the run's `now` and the answers given. Source:
independent.py:160-184. -/
theorem run_result_files {i : Inputs} {a : Args} {evs : List Event} {acts : List (Action × Event)}
    {j : JsonDoc} {doc : Option Document} {sj : Option JsonDoc} {e e' : Evidence}
    {st : Option (List StatedTime)} {ans : List Answer} {r : Report}
    (hargs : parseArgs i.argv = .args a) (hf : FilesOk a evs acts j doc sj)
    (hev : validateEvidence j = .ok e) (hst : StartsOk e sj st) (hurl : rpcClass a.rpc = .ask)
    (h : run i (evs ++ ans.map .answer) = some (.result e' r)) :
    e' = e ∧ ∃ qs w, verifyRun e doc st a.back a.ahead i.now ans = .done r qs w := by
  rw [(cli_valid hargs hf hev hst (ans.map .answer)).1] at h
  have hm : beginVerify i a e doc st =
      verifyMove i a.rpc e (verifyStart e doc st a.back a.ahead i.now) := by
    unfold beginVerify
    cases verifyStart e doc st a.back a.ahead i.now <;> simp only [hurl, verifyMove]
  rw [hm] at h
  simpa [List.map_map, Function.comp_def, verifyRun] using
    rv_move_result i a.rpc e _ (ans.map .answer) [] h

/-- **refused_signers_after_doc** . The signers file is
read in every case: after a PDF's digest, or a hexadecimal `--sha256`, a signers file that cannot
be read or does not scan is refused (`signersFile`), and the trace shows the order: the evidence,
the PDF, the signers file. -/
theorem refused_signers_after_doc {i : Inputs} {a : Args} {b : ByteArray} {j : JsonDoc}
    (hargs : parseArgs i.argv = .args a) (hscan : scanJson .file b = some j) :
    (∀ p dg s evs, a.pdf = some p → p ≠ [] → a.signers = some s → s ≠ [] →
      run i (.file (.bytes b) :: .digest (.digest dg) :: .file .failed :: evs) = some (.refused .signersFile) ∧
      trace i (.file (.bytes b) :: .digest (.digest dg) :: .file .failed :: evs) =
        [(.readFile a.evidence, .file (.bytes b)), (.hashFile p, .digest (.digest dg)), (.readFile s, .file .failed)] ∧
      ∀ bs, scanJson .file bs = none →
        run i (.file (.bytes b) :: .digest (.digest dg) :: .file (.bytes bs) :: evs) = some (.refused .signersFile)) ∧
    (∀ h dg s evs, (a.pdf = none ∨ a.pdf = some []) → a.sha256 = some h → h ≠ [] → digestOfText h = some dg →
      a.signers = some s → s ≠ [] →
      run i (.file (.bytes b) :: .file .failed :: evs) = some (.refused .signersFile) ∧
      trace i (.file (.bytes b) :: .file .failed :: evs) =
        [(.readFile a.evidence, .file (.bytes b)), (.readFile s, .file .failed)] ∧
      ∀ bs, scanJson .file bs = none →
        run i (.file (.bytes b) :: .file (.bytes bs) :: evs) = some (.refused .signersFile)) := by
  constructor
  · intro p dg s evs hp hn hs hne
    simp [run, trace, traceFrom, start, hargs, runFrom, traceAcc, step, hscan, afterEvidence, hp,
      afterDocument, hs, hne, finishWith]
    intro bs hb
    simp [hb, runFrom]
  · intro t dg s evs hp ht hn hd hs hne
    have hp := hp.resolve_right (A7_nonempty hargs).1
    simp [run, trace, traceFrom, start, hargs, runFrom, traceAcc, step, hscan, afterEvidence, hp,
        ht, hd, afterDocument, hs, hne, finishWith] <;>
      intro bs hb <;> simp [hb, runFrom]

/-- **X22** (the answer cap). One answer may be at most 32 MiB: `answerCap` is 32 × 1024 × 1024
bytes, the Python's `FULL_BLOCK_BYTES`. -/
theorem X22_answerCap : answerCap = 32 * 1024 * 1024 := rfl

/-- **X23** (the search window). The defaults of `--search-back` and `--search-ahead` are 8 and 64
blocks, and neither may exceed 7200: `searchBack`, `searchAhead` and `searchMost` are the
Python's `SEARCH_BACK`, `SEARCH_AHEAD` and `SEARCH_MOST`. -/
theorem X23_search : Chain.searchBack = 8 ∧ Chain.searchAhead = 64 ∧ Chain.searchMost = 7200 :=
  ⟨rfl, rfl, rfl⟩

/-- **X24** (the nesting limits). The deepest nesting of arrays and objects that the reader accepts
is 9994 levels for an answer (9993 values inside `"result"`; the envelope is one level) and 9998
for a file. These are the Python's measured limits: its own limit is the interpreter's recursion
budget, not one constant, and a deeper text raises `RecursionError` there. -/
theorem X24_jsonDepth : jsonDepth .answer = 9994 ∧ jsonDepth .file = 9998 := ⟨rfl, rfl⟩

/-- **X25** (`LOCAL`). The reason code of a refusal by the local check: `encoding`, `signature` and
`sender` give `signature`; `chain` gives `network`; `payload` and `commitment` give `payload`;
every other reason (`type`, `recipient`, `value`, `accessList`, `gas`, `fees`) gives `intent`. -/
theorem X25_localReason (r : TxReason) : Chain.localReason r =
    (if r = .encoding ∨ r = .signature ∨ r = .sender then .signature
     else if r = .chain then .network
     else if r = .payload ∨ r = .commitment then .payload
     else .intent) := by
  cases r <;> rfl

/-- **X26** (the exit codes). The exit code of an outcome is 0 for the three confirmed outcomes
(`pdf_confirmed`, `digest_confirmed`, `confirmed_no_file`), 1 for `mismatch` and `invalid`, and 2
for every other outcome. -/
theorem X26_exitOf (o : Outcome) : exitOf o =
    (if o = .pdfConfirmed ∨ o = .digestConfirmed ∨ o = .confirmedNoFile then 0
     else if o = .mismatch ∨ o = .invalid then 1 else 2) := by
  cases o <;> rfl

private theorem x27_position {env : LocateEnv} {ans : List Answer} {first : Transaction.Checked}
    {k : Nat} {q : Question} {a : Answer}
    (hfirst : Transaction.check env.raw env.chainId env.sender20 (some env.expected) = .ok first)
    (hq : (locateRun env ans).questions[k]? = some q) (ha : ans[k]? = some a) :
    ∃ (pre : List Question) (s : LocateState), pre.length = k ∧ s.nonce = first.intent.nonce ∧
      (∀ u, q = .nonce u → s.stage = .nonce) ∧
      locateRun env ans =
        drive locateStep LocateState.work (locateStep s a) (ans.drop (k + 1)) (q :: pre.reverse) := by
  have start : ∀ t s, locateStart env = .ask t s →
      s.nonce = first.intent.nonce ∧ ∀ u, t = .nonce u → s.stage = .nonce := by
    intro t s h
    simp only [locateStart, recover, hfirst] at h
    split at h <;> try contradiction
    unfold nextCandidate at h
    split at h <;> cases h
    · exact ⟨rfl, fun u hu => by cases hu⟩
    · exact ⟨rfl, fun _ _ => rfl⟩
  have keep : ∀ (pre : List Question) (t : Question) (s : LocateState) (b : Answer) (t' : Question)
      (s' : LocateState),
      (s.nonce = first.intent.nonce ∧ ∀ u, t = .nonce u → s.stage = .nonce) →
      locateStep s b = .ask t' s' →
      (s'.nonce = first.intent.nonce ∧ ∀ u, t' = .nonce u → s'.stage = .nonce) := by
    intro pre t s b t' s' hp h
    obtain ⟨hn, _⟩ := hp
    cases b with
    | result d =>
      simp only [locateStep] at h
      cases hs : s.stage <;> rw [hs] at h <;> dsimp only at h
      all_goals
        repeat' first | split at h | dsimp only at h
        all_goals try contradiction
        all_goals try (unfold nextCandidate at h; split at h)
        all_goals cases h
        all_goals exact ⟨hn, fun u hu => by first | rfl | cases hu⟩
    | _ => contradiction
  unfold locateRun at hq ⊢
  obtain ⟨pre, s, hk, ⟨hn, hs⟩, hr⟩ := r9_position
    (P := fun _ t s => s.nonce = first.intent.nonce ∧ ∀ u, t = .nonce u → s.stage = .nonce)
    hq ha start keep
  exact ⟨pre, s, hk, hn, hs, hr⟩

/-- **X27** (locate's nonce test). Step 2 of locate. When the first check accepted the file's
transaction as `first`, and a nonce question that locate asked at position `j` was answered with
a result that holds a well-formed quantity `n` (`Holds`, `quantityOf`): if `n` is at most
`first`'s nonce, locate ends there with `unavailable`, `not_in_final_history`, and the nonce
question is its last; otherwise its next question is the finalized head (asked without its
transactions). That locate asks the nonce question only once the receipts of step 1 found nothing
is outside this statement. -/
theorem X27_nonce {env : LocateEnv} {ans : List Answer} {first : Transaction.Checked} {j n : Nat}
    {u : List UInt8} {d : JsonDoc} {v : Json}
    (hfirst : Transaction.check env.raw env.chainId env.sender20 (some env.expected) = .ok first)
    (hj : (locateRun env ans).questions[j]? = some (.nonce u)) (ha : ans[j]? = some (.result d))
    (hv : Holds d v) (hn : quantityOf v = some n) :
    (n ≤ first.intent.nonce → (locateRun env ans).questions.length = j + 1 ∧
      ∃ w, locateRun env ans =
        .done (.verdict ⟨.unavailable, .notInFinalHistory⟩) (locateRun env ans).questions w) ∧
    (first.intent.nonce < n →
      (locateRun env ans).questions[j + 1]? = some (.block .finalized false)) := by
  obtain ⟨pre, s, hk, hs, hst, hr⟩ := x27_position hfirst hj ha
  have hq : quantity d = some n := (X14_quantity hv).trans hn
  have hstep : locateStep s (.result d) =
      if n ≤ first.intent.nonce then unavailableBy s .notInFinalHistory
      else .ask (.block .finalized false) { s with stage := .head } := by
    simp only [locateStep, hst u rfl, hq, hs]
  refine ⟨fun hle => ?_, fun hlt => ?_⟩
  · rw [hstep, ite_eq_left hle, unavailableBy] at hr
    obtain ⟨hlen, w, hw⟩ := r9_stop hk hr
    exact ⟨hlen.symm, w, hw⟩
  · rw [hstep, ite_eq_right (Nat.not_le.mpr hlt)] at hr
    rw [hr, ← hk]
    exact r9_follow locateStep LocateState.work _ _ _ pre _

private theorem x28_heights (l : List Nat) :
    fullHeights (l.map (fun k => Question.block (.num k) true)) = l := by
  induction l with
  | nil => rfl
  | cons k l ih => simp only [List.map_cons, fullHeights, ih]

private theorem x28_window (pre : List Question) (l : List Nat) (h : fullHeights pre = []) :
    fullHeights (pre ++ .block .finalized false :: l.map (fun k => Question.block (.num k) true)) = l := by
  rw [r12_full_append, h, List.nil_append]
  simp only [fullHeights, x28_heights]

private theorem x28_one {s : LocateState} {x : JsonDoc} {l : Listed} (j w : Nat)
    (hx : readListed x = some l) (he : l.sender = s.senderLower) (hn : s.nonce ≤ l.nonce) :
    scanListed s [x] j w ≠ .next := by
  rw [scanListed, hx]
  simp only [he, ne_eq, not_true_eq_false, false_or, Nat.not_lt.mpr hn, ↓reduceIte]
  repeat' split
  all_goals intro h; cases h

private theorem x28_next {s : LocateState} {d : JsonDoc} {b : FullBlock}
    (hb : readFullBlock d = .ok b) (hs : s.senderLower = s.env.sender.map lowerB)
    (hz : scanListed s b.transactions 0 s.work = .next) : firstRelevant s.env s.nonce b = none := by
  have h := scan_block hb s hs
  generalize firstRelevant s.env s.nonce b = y at h ⊢
  rcases y with _ | ⟨j, l⟩
  · rfl
  · obtain ⟨he, hn, x, hx, hscan⟩ := h
    exact absurd (hscan.symm.trans hz) (x28_one j s.work hx he hn)

private theorem x28_reason {s : LocateState} {xs : List JsonDoc} {i w k : Nat} {v : Verdict}
    (h : scanListed s xs i w = .verdict v k) : v.reason ≠ .notLocated := by
  induction xs generalizing i with
  | nil => simp [scanListed] at h
  | cons x xs ih =>
    rw [scanListed] at h
    repeat' first | exact ih h | exact ih _ h | split at h
    all_goals cases h
    all_goals simp

private theorem x28_last {env : LocateEnv} {ans : List Answer} {x : LocateEnd} {qs : List Question}
    {w : Nat} {first : Transaction.Checked}
    (h : locateRun env ans = .done x qs w)
    (hfirst : Transaction.check env.raw env.chainId env.sender20 (some env.expected) = .ok first) :
    ∃ pre q s a t, qs = pre ++ [q] ∧ ans[pre.length]? = some a ∧
      (s.env = env ∧ s.senderLower = s.env.sender.map lowerB ∧ s.nonce = first.intent.nonce ∧
        match s.stage with
        | .head => q = .block .finalized false ∧ fullHeights pre = []
        | .search n hi => q = .block (.num n) true ∧ ∃ pre₀ d hb,
            pre = pre₀ ++ .block .finalized false ::
              (List.range' (max 1 (s.env.statedNumber - s.env.back))
                (n - max 1 (s.env.statedNumber - s.env.back))).map (fun k => .block (.num k) true) ∧
            fullHeights pre₀ = [] ∧ ans[pre₀.length]? = some (.result d) ∧ readBlock d = .ok hb ∧
            hi = min hb.number (s.env.statedNumber + s.env.ahead) ∧
            max 1 (s.env.statedNumber - s.env.back) ≤ n ∧ n ≤ hi ∧
            ∀ i, i < n - max 1 (s.env.statedNumber - s.env.back) → ∃ d' b,
              ans[pre₀.length + 1 + i]? = some (.result d') ∧ readFullBlock d' = .ok b ∧
              firstRelevant s.env s.nonce b = none
        | .found .. => True
        | _ => fullHeights (pre ++ [q]) = []) ∧ locateStep s a = .done x t := by
  unfold locateRun at h
  have no (s : LocateState) (he : locateStart env = .done x s) : False := by
    simp only [locateStart, recover, hfirst] at he
    split at he <;> try contradiction
    unfold nextCandidate at he
    split at he <;> contradiction
  refine (drive_last h _ ?_ ?_).resolve_left (fun ⟨s, he, _⟩ => no s he)
  · intro q s he
    simp only [locateStart, recover, hfirst] at he
    split at he <;> try contradiction
    unfold nextCandidate at he
    split at he <;> cases he
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · intro pre q s a q' s' hp ha hstep
    obtain ⟨he, hl, hn, hq⟩ := hp
    cases a with
    | result d =>
      simp only [locateStep] at hstep
      cases hs : s.stage with
      | head =>
        rw [hs] at hstep hq
        dsimp only at hstep hq
        obtain ⟨rfl, hpre⟩ := hq
        split at hstep
        · contradiction
        · contradiction
        rename_i h0 hrb
        split at hstep
        · rename_i hle
          cases hstep
          refine ⟨he, hl, hn, ?_⟩
          dsimp only
          refine ⟨rfl, pre, d, h0, ?_, hpre, ha, hrb, rfl, Nat.le_refl _, hle,
            fun i hi => absurd hi (by omega)⟩
          simp
        · contradiction
      | search n hi =>
        rw [hs] at hstep hq
        dsimp only at hstep hq
        obtain ⟨rfl, pre₀, d₀, hb, hpre, hf0, ha0, hrb, hhi, hlo, hle, hall⟩ := hq
        split at hstep
        · contradiction
        · contradiction
        rename_i fb hfb
        split at hstep
        · rename_i hz
          split at hstep
          · rename_i hlt
            cases hstep
            refine ⟨he, hl, hn, ?_⟩
            dsimp only
            refine ⟨rfl, pre₀, d₀, hb, ?_, hf0, ha0, hrb, hhi, by omega, by omega, ?_⟩
            · rw [hpre, show n + 1 - max 1 (s.env.statedNumber - s.env.back) =
                  (n - max 1 (s.env.statedNumber - s.env.back)) + 1 by omega, List.range'_concat,
                show max 1 (s.env.statedNumber - s.env.back) +
                  1 * (n - max 1 (s.env.statedNumber - s.env.back)) = n by omega]
              simp
            · intro i hi'
              by_cases hlt' : i < n - max 1 (s.env.statedNumber - s.env.back)
              · exact hall i hlt'
              · have hi_eq : pre₀.length + 1 + i = pre.length := by
                  rw [hpre]; simp; omega
                exact ⟨d, fb, by rw [hi_eq]; exact ha, hfb, x28_next hfb hl hz⟩
          · contradiction
        · contradiction
        · contradiction
        · cases hstep
          refine ⟨he, hl, hn, ?_⟩
          exact trivial
      | _ =>
        rw [hs] at hstep hq
        dsimp only at hstep hq
        repeat' first | split at hstep | dsimp only at hstep
        all_goals try contradiction
        all_goals try (unfold nextCandidate at hstep; split at hstep)
        all_goals cases hstep
        all_goals refine ⟨he, hl, hn, ?_⟩
        all_goals try dsimp only
        all_goals first | (rw [r12_full_append, hq]; rfl) | exact ⟨rfl, hq⟩
    | _ => contradiction

/-- **X28** (locate searches the whole window). When locate ends with `unavailable`,
`not_located`: the first check accepted the file's transaction (`first`); the run's questions are
some questions `pre`, then the finalized head (asked without its transactions), answered (at
position `pre.length`) with a well-formed block `hb`, then the full blocks of the heights from
`lo = max 1 (stated - back)` to `hi = min hb.number (stated + ahead)`, each once and in ascending
order (none when `hi < lo`), and nothing after them; those heights are all the full blocks the
run asked (`fullHeights`); and each of them was answered (at its position) with a well-formed
full block in which no listed transaction is the sender's at a nonce not below `first`'s
(`firstRelevant` is `none`). -/
theorem X28_window {env : LocateEnv} {ans : List Answer} {qs : List Question} {w : Nat}
    (h : locateRun env ans = .done (.verdict ⟨.unavailable, .notLocated⟩) qs w) :
    ∃ (first : Transaction.Checked) (pre : List Question) (d : JsonDoc) (hb : Block),
      Transaction.check env.raw env.chainId env.sender20 (some env.expected) = .ok first ∧
      ans[pre.length]? = some (.result d) ∧ readBlock d = .ok hb ∧
      qs = pre ++ .block .finalized false :: (List.range' (max 1 (env.statedNumber - env.back))
        (min hb.number (env.statedNumber + env.ahead) + 1 - max 1 (env.statedNumber - env.back))).map
          (fun k => .block (.num k) true) ∧
      fullHeights qs = List.range' (max 1 (env.statedNumber - env.back))
        (min hb.number (env.statedNumber + env.ahead) + 1 - max 1 (env.statedNumber - env.back)) ∧
      ∀ i, i < min hb.number (env.statedNumber + env.ahead) + 1 - max 1 (env.statedNumber - env.back) →
        ∃ d' b, ans[pre.length + 1 + i]? = some (.result d') ∧ readFullBlock d' = .ok b ∧
          firstRelevant env first.intent.nonce b = none := by
  cases hf : Transaction.check env.raw env.chainId env.sender20 (some env.expected) with
  | error err => cases err <;> simp [locateRun, locateStart, recover, hf, drive] at h
  | ok first =>
    obtain ⟨pre, q, s, a, t, rfl, ha, ⟨he, hl, hn, hp⟩, hstep⟩ := x28_last h hf
    cases a with
    | result d =>
      simp only [locateStep, unavailableBy] at hstep
      cases hs : s.stage with
      | head =>
        rw [hs] at hstep hp
        dsimp only at hstep hp
        obtain ⟨rfl, hpre⟩ := hp
        split at hstep
        · cases hstep
        · cases hstep
        rename_i h0 hrb
        split at hstep
        · cases hstep
        rename_i hlt
        rw [he] at hlt
        have e0 : min h0.number (env.statedNumber + env.ahead) + 1 -
            max 1 (env.statedNumber - env.back) = 0 := by omega
        have hqs : pre ++ [Question.block .finalized false] = pre ++ .block .finalized false ::
            (List.range' (max 1 (env.statedNumber - env.back))
              (min h0.number (env.statedNumber + env.ahead) + 1 -
                max 1 (env.statedNumber - env.back))).map (fun k => .block (.num k) true) := by
          rw [e0]; rfl
        refine ⟨first, pre, d, h0, rfl, ha, hrb, hqs, by rw [hqs]; exact x28_window _ _ hpre, ?_⟩
        intro i hi
        omega
      | search n hi =>
        rw [hs] at hstep hp
        dsimp only at hstep hp
        obtain ⟨rfl, pre₀, d₀, hb, hpre, hf0, ha0, hrb, hhi, hlo, hle, hall⟩ := hp
        split at hstep
        · cases hstep
        · cases hstep
        rename_i fb hfb
        split at hstep
        · rename_i hz
          split at hstep
          · cases hstep
          rename_i hge
          rw [he] at hhi hlo hpre
          rw [he, hn] at hall
          have hlen : pre.length = pre₀.length + 1 + (n - max 1 (env.statedNumber - env.back)) := by
            rw [hpre]; simp; omega
          have hqs : pre ++ [Question.block (.num n) true] = pre₀ ++ .block .finalized false ::
              (List.range' (max 1 (env.statedNumber - env.back))
                (min hb.number (env.statedNumber + env.ahead) + 1 -
                  max 1 (env.statedNumber - env.back))).map (fun k => .block (.num k) true) := by
            rw [← hhi, hpre, show hi + 1 - max 1 (env.statedNumber - env.back) =
                (n - max 1 (env.statedNumber - env.back)) + 1 by omega, List.range'_concat,
              show max 1 (env.statedNumber - env.back) +
                1 * (n - max 1 (env.statedNumber - env.back)) = n by omega]
            simp
          refine ⟨first, pre₀, d₀, hb, rfl, ha0, hrb, hqs, by rw [hqs]; exact x28_window _ _ hf0, ?_⟩
          intro i hi'
          by_cases hlt' : i < n - max 1 (env.statedNumber - env.back)
          · exact hall i hlt'
          · have hi_eq : pre₀.length + 1 + i = pre.length := by omega
            refine ⟨d, fb, by rw [hi_eq]; exact ha, hfb, ?_⟩
            have hr := x28_next hfb hl hz
            rwa [he, hn] at hr
        · rename_i v k hz
          cases hstep
          exact absurd rfl (x28_reason hz)
        · cases hstep
        · cases hstep
      | _ =>
        rw [hs] at hstep
        repeat' first | dsimp only at hstep | split at hstep | unfold nextCandidate at hstep
        all_goals cases hstep
    | _ => cases hstep

/-! ## The complete search, including failures and an incomplete answer stream -/

/-- **X29**. At most 16 siblings may join the file's own transaction (checks.py:70,105-113).
R12c_candidates bounds the resulting receipt queries. Here we pin the constant itself. -/
theorem X29_siblings : Chain.siblings = 16 := rfl

private theorem lc_query (q : Question) (s : LocateState) (ans : List Answer)
    (k : JsonDoc → List Answer → SubRun LocateEnd)
    (h : ∀ d tail, drive locateStep LocateState.work (locateStep s (.result d)) tail [] = k d tail) :
    drive locateStep LocateState.work (.ask q s) ans [] = LocateContract.query q s.work ans k := by
  cases ans with
  | nil => rfl
  | cons a tail =>
    cases a with
    | result d =>
      rw [locate_cons, h]
      simp only [LocateContract.query]
      cases k d tail <;> simp [after]
    | _ => simp [drive, locateStep, unavailableBy, LocateContract.query]

private theorem lc_confirm (env : LocateEnv) (nonce w n i : Nat)
    (tx : Transaction.Checked) (b : FullBlock) (ans : List Answer) :
    drive locateStep LocateState.work (.ask (.receipt tx.hash)
      ⟨w, env, env.sender.map lowerB, nonce, .found ⟨tx.raw, tx.hash⟩ n b.hash i b.timestamp⟩) ans [] =
      LocateContract.confirm tx n i b w ans := by
  unfold LocateContract.confirm
  apply lc_query
  intro d tail
  cases hr : readReceipt d with
  | ok r =>
    simp only [locateStep, hr, Prod.mk.injEq]
    split <;> simp [drive, unavailableBy, LocateContract.unavailable]
  | _ => simp [locateStep, hr, drive, unavailableBy, LocateContract.unavailable]

private theorem lc_judge (env : LocateEnv) (nonce w n hi idx : Nat) (ans : List Answer)
    {d : JsonDoc} {b : FullBlock} {l : Listed} (hb : readFullBlock d = .ok b)
    (hl : firstRelevant env nonce b = some (idx, l)) :
    drive locateStep LocateState.work
      (locateStep ⟨w, env, env.sender.map lowerB, nonce, .search n hi⟩ (.result d)) ans [] =
      LocateContract.judge env nonce n idx b l w ans := by
  have hs := scan_block hb ⟨w, env, env.sender.map lowerB, nonce, .search n hi⟩ rfl
  simp only [hl] at hs
  obtain ⟨he, hn, x, hx, hs⟩ := hs
  have skip : ¬ (l.sender ≠ env.sender.map lowerB ∨ l.nonce < nonce) := by
    simp [he, Nat.not_lt.mpr hn]
  simp only [locateStep, hb, hs, scanListed, hx, ite_eq_right skip, LocateContract.judge, gt_iff_lt]
  by_cases high : nonce < l.nonce
  · simp [high, drive, LocateContract.unavailable]
  by_cases kind : l.type ≠ 2
  · simp [high, kind, drive, LocateContract.unavailable]
  simp only [ite_eq_right high, ite_eq_right kind]
  cases l.signed with
  | malformed | tooLong => simp [drive, LocateContract.unavailable]
  | bytes raw =>
    simp only [recover]
    cases Transaction.decodeTx raw with
    | error => simp [drive, LocateContract.unavailable]
    | ok p =>
      obtain ⟨f, who⟩ := p
      by_cases ok : who = env.sender20 ∧ f.nonce = nonce
      · simp only [ok.1, ok.2, ne_eq, not_true_eq_false, or_self, ↓reduceIte, and_self]
        cases Transaction.check raw env.chainId env.sender20 (some env.expected) with
        | ok tx => exact lc_confirm env nonce (w + 2) n idx tx b ans
        | error err => cases err <;> simp [drive]
      · have bad : who ≠ env.sender20 ∨ f.nonce ≠ nonce := by
          by_cases hw : who = env.sender20
          · exact .inr (fun hn' => ok ⟨hw, hn'⟩)
          · exact .inl hw
        simp only [ite_eq_left bad, ite_eq_right ok, drive, LocateContract.unavailable, List.reverse_nil]

private theorem lc_blocks (env : LocateEnv) (nonce w hi : Nat) (len : Nat)
    (n : Nat) (h : hi = n + len) (ans : List Answer) :
    drive locateStep LocateState.work (.ask (.block (.num n) true)
      ⟨w, env, env.sender.map lowerB, nonce, .search n hi⟩) ans [] =
      LocateContract.blocks env nonce w (firstRelevant env nonce) (List.range' n (len + 1)) ans := by
  induction len generalizing n ans
  all_goals
    rw [List.range'_succ, LocateContract.blocks]
    apply lc_query
    intro d tail
    cases hb : readFullBlock d with
    | absent | malformed => simp [locateStep, hb, drive, unavailableBy, LocateContract.unavailable]
    | ok b =>
      dsimp only
      cases hl : firstRelevant env nonce b with
      | some p =>
        obtain ⟨idx, l⟩ := p
        exact lc_judge env nonce w n hi idx tail hb hl
      | none =>
        have hs := scan_block hb ⟨w, env, env.sender.map lowerB, nonce, .search n hi⟩ rfl
        simp only [hl] at hs
        simp only [locateStep, hb, hs]
        first
        | have last : ¬ n < hi := by omega
          simp [last, drive, unavailableBy, LocateContract.blocks, LocateContract.unavailable]
        | rename_i len ih
          rw [ite_eq_left (show n < hi by omega)]
          exact ih (n + 1) (by omega) tail

private theorem lc_history (env : LocateEnv) (nonce w : Nat) (ans : List Answer) :
    drive locateStep LocateState.work (.ask (.nonce env.sender)
      ⟨w, env, env.sender.map lowerB, nonce, .nonce⟩) ans [] =
      LocateContract.history env nonce w (firstRelevant env nonce) ans := by
  unfold LocateContract.history
  apply lc_query
  intro d rest
  simp only [locateStep]
  cases quantity d with
  | none => simp [drive, unavailableBy, LocateContract.unavailable]
  | some count =>
    by_cases stop : count ≤ nonce
    · simp [stop, drive, unavailableBy, LocateContract.unavailable]
    simp only [ite_eq_right stop]
    apply lc_query
    intro head tail
    simp only [locateStep]
    cases readBlock head with
    | absent | malformed => simp [drive, unavailableBy, LocateContract.unavailable]
    | ok b =>
      dsimp only
      generalize max 1 (env.statedNumber - env.back) = lo
      generalize min b.number (env.statedNumber + env.ahead) = hi
      by_cases ok : lo ≤ hi
      · rw [ite_eq_left ok, show hi + 1 - lo = hi - lo + 1 by omega]
        exact lc_blocks env nonce w hi (hi - lo) lo (by omega) tail
      · simp [ok, show hi + 1 - lo = 0 by omega, LocateContract.blocks, drive, unavailableBy, LocateContract.unavailable]

private theorem lc_receipts (env : LocateEnv) (nonce w : Nat) (stage : LocateStage)
    (cs : List Transaction.Checked) (ans : List Answer) :
    drive locateStep LocateState.work
      (nextCandidate ⟨w, env, env.sender.map lowerB, nonce, stage⟩
        (cs.map fun tx => ⟨tx.raw, tx.hash⟩)) ans [] =
      LocateContract.receipts env nonce w (firstRelevant env nonce) cs ans := by
  induction cs generalizing ans stage with
  | nil =>
    rw [LocateContract.receipts, List.map_nil, nextCandidate]
    exact lc_history env nonce w ans
  | cons c cs ih =>
    rw [LocateContract.receipts, List.map_cons, nextCandidate]
    apply lc_query
    intro d rest
    simp only [locateStep]
    cases readReceipt d with
    | malformed => simp [unavailableBy, drive, LocateContract.unavailable]
    | absent => exact ih _ _
    | ok r =>
      dsimp only
      apply lc_query
      intro block tail
      simp only [locateStep]
      cases readBlock block with
      | absent | malformed => simp [unavailableBy, drive, LocateContract.unavailable]
      | ok b =>
        dsimp only
        by_cases good : b.hash = r.blockHash ∧ b.txAt r.transactionIndex = some c.hash
        · rw [ite_eq_left good]
          unfold Block.txAt at good
          rw [ite_eq_left good]
          simp [drive]
        · rw [ite_eq_right good]
          unfold Block.txAt at good
          rw [ite_eq_right good]
          exact ih _ _

/-- **locate_spec** (checks.py:89-163). On every answer stream, locate checks the file
and up to 32 other attempts, then tries the resulting candidates in order. A matching
receipt and block give the location immediately. A missing block stops the check.
Only after all misses does it query
the nonce and, if advanced, search the finalized range. It judges the first relevant
listing, including the decoded signer and nonce, and checks the replacement's receipt.
The questions, ending and work agree with this list procedure, even on a refusal
or a stream that ends early. See LocateContract.lean and X29_siblings. -/
theorem locate_spec (env : LocateEnv) (ans : List Answer) :
    locateRun env ans =
      match Transaction.check env.raw env.chainId env.sender20 (some env.expected) with
      | .error .noReason => .refused .chainIdZero [] 1
      | .error (.reason r) => .done (.verdict ⟨.invalid, localReason r⟩) [] 1
      | .ok first =>
        match candidatesLoop env first.intent.nonce (env.others.take 32) [first] 1 with
        | .error w => .refused .chainIdZero [] w
        | .ok (cs, w) =>
          LocateContract.receipts env first.intent.nonce w (firstRelevant env first.intent.nonce) cs ans := by
  simp only [locateRun, locateStart, recover, X29_siblings]
  cases Transaction.check env.raw env.chainId env.sender20 (some env.expected) with
  | error err => cases err <;> simp [drive]
  | ok first =>
    have h := candidate_loop env first.intent.nonce (env.others.take 32) [first] 1 (by simp)
    cases hc : candidatesLoop env first.intent.nonce (env.others.take 32) [first] 1 with
    | error k =>
      simp only [hc, List.map_cons, List.map_nil] at h
      simp only [hc, show 2 * 16 = 32 from rfl, h, drive, List.reverse_nil]
    | ok p =>
      obtain ⟨cs, w⟩ := p
      simp only [hc, List.map_cons, List.map_nil] at h
      simp only [hc, show 2 * 16 = 32 from rfl, h.2]
      exact lc_receipts env first.intent.nonce w .nonce cs ans

/-- **X30**. The last block second the two readers permit is the last
UTC second of year 9999 (chain.py:121,139, DIS-2). The integer digit limit
is Python's 4300 (spec section 4b). The longest supported civil time text
uses 32 characters (Checker/Time.lean, DIS-28 and DIS-29). -/
theorem X30_limits : Chain.maxTimestamp = 253402300799 ∧ Json.maxIntDigits = 4300 ∧
    Time.dateMax = 32 := ⟨rfl, rfl, rfl⟩

private theorem rc_iso (t : Moment) :
    Time.isoTime t = (timeText t).dropLast ++ bytesOf "+00:00" := by
  simp only [Time.isoTime, Time.stamp, timeText, BProof.padDec_eq, BProof.civil_eq,
    List.dropLast_concat]
  rfl

private theorem rc_date (r : Report) :
    Render.dateText r = match r.chain.recordedTime.orElse (fun _ => r.chain.provisionalTime) with
      | none => bytesOf "an unknown time"
      | some t => (timeText t).dropLast ++ bytesOf "+00:00" := by
  unfold Render.dateText
  cases r.chain.recordedTime with
  | some t => exact rc_iso t
  | none =>
    cases r.chain.provisionalTime with
    | some t => exact rc_iso t
    | none => rfl

private theorem rc_reason (r : Report) :
    Render.reasonText r = match r.chain.reason with
      | some x => bytesOf (reasonCode x)
      | none => if r.commitment.matched then bytesOf "evidence" else bytesOf "commitment" := by
  unfold Render.reasonText
  cases r.chain.reason with
  | some x => exact W8 x
  | none => cases r.commitment.matched <;> rfl

/-- **X31**. Every result's entire stderr line is the Python sentence selected
by reason, early-file flag and outcome, with the recorded date preferred to the
provisional date, followed by the move or resend note and one newline. The
Python tables are written out in ReportContract.lean. -/
theorem X31_stderr (e : Evidence) (r : Report) :
    let early := e.camelKind && decide (e.kind = .evidenceBeforeFinality)
    let date := match r.chain.recordedTime.orElse (fun _ => r.chain.provisionalTime) with
      | none => bytesOf "an unknown time"
      | some t => (timeText t).dropLast ++ bytesOf "+00:00"
    let why := match r.chain.reason with
      | some x => bytesOf (reasonCode x)
      | none => if r.commitment.matched then bytesOf "evidence" else bytesOf "commitment"
    (render (.result e r)).stderr =
      ReportContract.sentence r.chain.reason early date why (outcome r.toResult) ++ note e r ++ [10] := by
  have he : e.rawEarly = (e.camelKind && decide (e.kind = .evidenceBeforeFinality)) := by
    unfold Evidence.rawEarly
    cases e.kind <;> rfl
  simp only [render, ReportContract.sentence_eq, he, BProof.note_eq, rc_date, rc_reason] <;> rfl

/-- **X32**. The facts used for the outcome are exactly the reported document,
commitment, chain status, finality and readiness. This also pins the input to the
exit table in X7 and X26. -/
theorem X32_facts (r : Report) :
    r.toResult = ⟨r.document, r.commitment, ⟨r.chain.status, r.chain.finality⟩, r.evidenceReady⟩ := rfl

/-- **X33**. The command treats the raw file as early exactly on the camelCase
early kind. It reaches the missing blockNumber key exactly on such a file when
there is an inclusion, its transaction hash is unchanged, and the height is
spelled in snake case. -/
theorem X33_early (e : Evidence) (r : Report) :
    (e.rawEarly = true ↔ e.camelKind = true ∧ e.kind = .evidenceBeforeFinality) ∧
    (Ending.printsThenRefuses e r = true ↔
      e.camelKind = true ∧ e.kind = .evidenceBeforeFinality ∧
      r.chain.finality ≠ .noInclusion ∧
      (∃ t, e.transaction = some t ∧ r.chain.transactionHash = some t.hash) ∧
      e.camelBlockNumber = false) := by
  have he : e.rawEarly = true ↔ e.camelKind = true ∧ e.kind = .evidenceBeforeFinality := by
    cases h : e.kind <;> simp [Evidence.rawEarly, h]
  refine ⟨he, ?_⟩
  simp only [Ending.printsThenRefuses, Bool.and_eq_true, he, Bool.not_eq_true']
  cases r.chain.finality <;> cases r.chain.transactionHash <;> cases e.transaction <;>
    simp [and_assoc]

/-- **X34**. The question's malformed-answer predicate in R9b is exactly the
failure of the Python shapes on decoded JSON. In particular null is a bad
quantity, but it is not a malformed block or receipt. -/
theorem X34_malformed {d : JsonDoc} {v : Json} (h : Holds d v) (q : Question) :
    malformedFor q d = true ↔
      match q with
      | .chainId | .nonce _ => quantityOf v = none
      | .block _ false => blockOf v = .malformed
      | .block _ true => fullBlockOf v = .malformed
      | .receipt _ => receiptOf v = .malformed := by
  have hm {α} (x : Read α) : x.isMalformed = true ↔ x = .malformed := by
    cases x <;> simp [Read.isMalformed]
  obtain ⟨_, hb, _, hf, _, hr⟩ := X14_class h
  cases q with
  | block _ full => cases full <;> simp [malformedFor, hm, hb, hf]
  | receipt _ => exact (hm _).trans hr
  | _ => simp [malformedFor, X14_quantity h]

/-- **X35**. For every accepted command, even outside argsShape, the signed
window sizes at the end of option processing (with defaults) are exactly the
sizes that will be used. In particular a negative size cannot become zero by
truncation. -/
theorem X35_windows {argv : List (List UInt8)} {a : Args} (h : parseArgs argv = .args a) :
    ∃ s, Cli.consume Cli.Seen.empty (Cli.classifyAll false [] argv) = .reading s ∧
      s.back.getD 8 = (a.back : Int) ∧ s.ahead.getD 64 = (a.ahead : Int) := by
  unfold parseArgs at h
  split at h
  · rename_i s hs
    refine ⟨s, hs, ?_⟩
    unfold Cli.finish at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    cases h
    simp only
    have he (o : Option Int) (n : Nat) : Cli.numberOr o n = o.getD n := by
      cases o <;> rfl
    simp [he] at *
    omega
  · cases h
  · cases h

private theorem length_part_valid {prev : Option (List UInt8)} {rev n : List UInt8}
    (h : CurlArgs.lengthPart prev rev = some n) :
    (prev = none ∨ prev = some n) ∧ validLength n ∧ CurlArgs.trimBlanks rev.reverse = n := by
  unfold CurlArgs.lengthPart at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  simp_all [validLength, CurlArgs.isDigit]

private theorem lengths_valid {prev : Option (List UInt8)} {v rev n : List UInt8}
    (h : CurlArgs.lengths prev v rev = some n) :
    (prev = none ∨ prev = some n) ∧ validLength n ∧
    ∀ x ∈ lengthValues v rev.reverse, x = n := by
  induction v generalizing prev rev with
  | nil =>
    rw [CurlArgs.lengths] at h
    obtain ⟨a,b,c⟩ := length_part_valid h
    exact ⟨a, b, by simpa [lengthValues]⟩
  | cons c cs ih =>
    rw [CurlArgs.lengths] at h
    by_cases he : c = 44
    · simp only [he, ↓reduceIte] at h
      split at h <;> try contradiction
      rename_i m hm
      obtain ⟨a,b,f⟩ := ih h
      simp only [reduceCtorEq, false_or, Option.some.injEq] at a
      subst m
      obtain ⟨d,_,g⟩ := length_part_valid hm
      exact ⟨d, b, by simpa [lengthValues, he, g] using f⟩
    · simp only [he, ↓reduceIte] at h
      simpa [lengthValues, he] using ih h

private theorem fields_valid (hs : List (List UInt8 × List UInt8)) {prev : Option (List UInt8)}
    {seen : Bool} (h : CurlArgs.framingOk hs prev seen = true) (p : ∀ x, prev = some x → validLength x) :
    (transferCodings hs = [] ∨ (seen = false ∧ transferCodings hs = [bytesOf "chunked"])) ∧
    ∃ x, validLength x ∧ (prev = none ∨ prev = some x) ∧
      ∀ kv ∈ hs, kv.1.map Rpc.lowerB = bytesOf "content-length" →
        ∀ y ∈ lengthValues kv.2 [], y = x := by
  have hlo : CurlArgs.lower = Rpc.lowerB := rfl
  have hl : CurlArgs.lengthField = bytesOf "content-length" := by decide +kernel
  have ht : CurlArgs.transferField = bytesOf "transfer-encoding" := by decide +kernel
  have hc : CurlArgs.chunked = bytesOf "chunked" := by decide +kernel
  have hd : bytesOf "content-length" ≠ bytesOf "transfer-encoding" := by decide +kernel
  induction hs generalizing prev seen with
  | nil =>
    refine ⟨Or.inl rfl, ?_⟩
    cases prev with
    | none => exact ⟨[48], by simp [validLength], Or.inl rfl, by simp⟩
    | some x => exact ⟨x, p x rfl, Or.inr rfl, by simp⟩
  | cons kv rest ih =>
    rcases kv with ⟨k,v⟩
    rw [CurlArgs.framingOk] at h
    simp only [hlo, hl, ht, hc] at h
    split at h
    · rename_i he
      split at h <;> try contradiction
      rename_i n hn
      obtain ⟨a,b,f⟩ := lengths_valid hn
      obtain ⟨c, x, d, e, g⟩ := ih h (by simp [b])
      simp only [reduceCtorEq, false_or, Option.some.injEq] at e
      subst x
      exact ⟨by simpa [transferCodings, he, hd] using c, n, b, a, by
        intro kv hkv hk
        rcases List.mem_cons.mp hkv with rfl | hin
        · exact f
        · exact g kv hin hk⟩
    · rename_i he
      split at h
      · rename_i ht'
        split at h <;> try contradiction
        rename_i hseen
        simp at hseen
        obtain ⟨c, x, d, e, g⟩ := ih h p
        simp at c
        exact ⟨Or.inr ⟨hseen.1, by simpa [transferCodings, ht', hseen.2] using c⟩,
          x, d, e, by
            intro kv hkv hk
            rcases List.mem_cons.mp hkv with rfl | hin
            · exact (he hk).elim
            · exact g kv hin hk⟩
      · rename_i ht'
        obtain ⟨c, x, d, e, g⟩ := ih h p
        exact ⟨by simpa [transferCodings, ht'] using c, x, d, e, by
            intro kv hkv hk
            rcases List.mem_cons.mp hkv with rfl | hin
            · exact (he hk).elim
            · exact g kv hin hk⟩

private theorem reply_fields {b : ByteArray} {fuel i status : Nat}
    {hs : List (List UInt8 × List UInt8)} {body : ByteArray}
    (h : CurlArgs.replyFrom b fuel i = .reply status hs body) :
    200 ≤ status ∧ CurlArgs.framingOk hs none false = true := by
  induction fuel generalizing i with
  | zero => simp [CurlArgs.replyFrom] at h
  | succ fuel ih =>
    rw [CurlArgs.replyFrom] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h
    · exact ih h
    · cases h
      simp_all

private theorem live_fields {out : ByteArray} {exit status : Nat}
    {hs : List (List UInt8 × List UInt8)} {body : ByteArray}
    (h : CurlArgs.liveReply exit out = .reply status hs body) :
    exit = 0 ∧ 200 ≤ status ∧ CurlArgs.framingOk hs none false = true := by
  unfold CurlArgs.liveReply at h
  split at h <;> try contradiction
  rename_i he
  simp at he
  subst exit
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i hx
  simp only [CurlArgs.replyOf, ↓reduceIte] at hx
  have hg := reply_fields hx
  split at h
  · cases h; exact ⟨rfl, hg⟩
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact ⟨rfl, hg⟩

/-- **X37**. A reply accepted from curl's output, in the live command or in
the replay format, requires success from curl and a final status. All the
lengths in the parsed headers (even in comma lists) have one common decimal
spelling of one to twenty digits. Only a single chunked transfer coding is
permitted. -/
theorem X37_framing {exit status : Nat} {out body : ByteArray}
    {hs : List (List UInt8 × List UInt8)}
    (h : CurlArgs.liveReply exit out = .reply status hs body ∨
         CurlArgs.replyOf exit out = .reply status hs body) :
    exit = 0 ∧ 200 ≤ status ∧
    (transferCodings hs = [] ∨ transferCodings hs = [bytesOf "chunked"]) ∧
    ∃ x, validLength x ∧ ∀ kv ∈ hs, kv.1.map Rpc.lowerB = bytesOf "content-length" →
      ∀ y ∈ lengthValues kv.2 [], y = x := by
  have hw : exit = 0 ∧ 200 ≤ status ∧ CurlArgs.framingOk hs none false = true := by
    rcases h with h | h
    · exact live_fields h
    · unfold CurlArgs.replyOf at h
      split at h <;> try contradiction
      exact ⟨by assumption, reply_fields h⟩
  obtain ⟨a,b,c⟩ := hw
  obtain ⟨ht, x, d, _, e⟩ := fields_valid hs c (by simp)
  exact ⟨a, b, by simpa using ht, x, d, e⟩

/-- **X38**. No protocol switch was requested. If the leading status line
is read as 101 the reader fails, whatever follows. The header prefix bound
is 100 KiB (httpcore._async.http11.MAX_INCOMPLETE_EVENT_SIZE, applied here
also to complete prefixes). -/
theorem X38_switch (b : ByteArray) (exit e : Nat)
    (hl : CurlArgs.lineEnd b 102400 0 = some e)
    (hs : CurlArgs.statusOf (CurlArgs.lineAt b 0 e) = some 101) :
    CurlArgs.headerLimit = 102400 ∧ CurlArgs.replyOf exit b = .failed := by
  refine ⟨rfl, ?_⟩
  unfold CurlArgs.replyOf
  split
  · rw [CurlArgs.replyFrom]
    simp only [CurlArgs.headerLimit, Nat.sub_zero, hl, hs]
    split <;> simp
  · rfl

/-- **X39**. With plain URL and path values, `--rpc URL PATH --` consumes
the trailing delimiter. A trailing `--unknown`, a bare `--pdf` or an empty joined search value
instead ends in usage. These are outside argsShape. -/
theorem X39_arguments {url path : List UInt8} (hu : plain url = true) (hp : plain path = true) :
    let cmd := [bytesOf "--rpc", url, path]
    parseArgs (cmd ++ [bytesOf "--"]) = .args ⟨path, url, none, none, none, 8, 64⟩ ∧
    (∃ msg, parseArgs (cmd ++ [bytesOf "--unknown"]) = .usage msg) ∧
    (∃ msg, parseArgs (cmd ++ [bytesOf "--pdf"]) = .usage msg) ∧
    (∃ msg, parseArgs (cmd ++ [bytesOf "--search-ahead="]) = .usage msg) ∧
    (∃ msg, parseArgs (cmd ++ [bytesOf "--search-back="]) = .usage msg) := by
  obtain ⟨u,v⟩ := cli_plain hu
  obtain ⟨p,q⟩ := cli_plain hp
  have h (a : List UInt8) :
      Cli.classifyAll false [] ([bytesOf "--rpc", url, path] ++ [a]) =
      (.opt .rpc none false, bytesOf "--rpc") :: (.value, url) :: (.value, path) ::
        Cli.classifyAll false [] [a] := by
    simp only [List.cons_append, List.nil_append]
    rw [cli_class_cons _ _ (by decide), cli_class_cons _ _ u, cli_class_cons _ _ p, v, q]
    rfl
  simp only [parseArgs, h]
  exact ⟨rfl, ⟨_,rfl⟩, ⟨_,rfl⟩, ⟨_,rfl⟩, ⟨_,rfl⟩⟩

/-- **X40**. An argument error prints the usage at 80 columns, program name,
message and newline. -/
theorem X40_usage (msg : List UInt8) :
    (render (.usage msg)).stderr =
      bytesOf ("usage: baif-verify [-h] --rpc RPC [--pdf PDF | --sha256 SHA256]\n" ++
        "                   [--signers SIGNERS] [--search-back N] [--search-ahead N]\n" ++
        "                   evidence\n") ++ bytesOf "baif-verify: error: " ++ msg ++ [10] := by
  have u : Render.usageText =
      bytesOf ("usage: baif-verify [-h] --rpc RPC [--pdf PDF | --sha256 SHA256]\n" ++
        "                   [--signers SIGNERS] [--search-back N] [--search-ahead N]\n" ++
        "                   evidence\n") := by decide +kernel
  have p : Render.errorPrefix = bytesOf "baif-verify: error: " := by decide +kernel
  simp only [render, u, p]

/-- **X41**. In a JSON object with a missing or invalid package kind, the
first error is at packageKind, or at package_kind when that is the spelling
read. A surrogate in a key causes a prior error at the object itself. -/
theorem X41_packageKind {d : JsonDoc} {xs} (h : Holds d (.obj xs))
    (bad : (fieldVal xs ⟨"packageKind", "package_kind"⟩).bind kindOf = none) :
    validateEvidence d = .error
      (if Ev.surrogateKey d then []
       else if !hasKey xs "packageKind" && hasKey xs "package_kind" then bytesOf "package_kind"
       else bytesOf "packageKind") := by
  have hk : Ev.req d Ev.fPackageKind Ev.kindOf = none :=
    (member_req h Ev.fPackageKind ⟨"packageKind","package_kind"⟩ rfl rfl ev_kind).trans bad
  have hn : Ev.evidenceOf d = none := by
    rw [Ev.evidenceOf, hk]
    split <;> rfl
  have a : Ev.hasKey d Ev.fPackageKind.camel = hasKey xs "packageKind" := member_has h _
  have b : Ev.hasKey d Ev.fPackageKind.snake = hasKey xs "package_kind" := member_has h _
  have he : Ev.leafWhere [] d Ev.fPackageKind true false (fun x => (Ev.kindOf x).isSome) =
      some (if !hasKey xs "packageKind" && hasKey xs "package_kind" then bytesOf "package_kind"
       else bytesOf "packageKind") := by
    rw [← a, ← b]
    unfold Ev.req Ev.fieldVal Ev.keyed at hk
    unfold Ev.leafWhere Ev.keyed Ev.hasKey
    cases hc : d.field Ev.fPackageKind.camel <;> cases hs : d.field Ev.fPackageKind.snake <;>
      simp_all only [Bool.false_and, Bool.false_or, Bool.true_and, Option.isSome_none, Option.isSome_some,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Ev.locAt] <;> rfl
  rw [validateEvidence, hn]
  have ho := (slice_kinds h).2.2.1
  cases sk : Ev.surrogateKey d <;>
    simp only [Ev.receiptWhere, he, Ev.modelPre, ho, sk, Bool.true_and, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, Ev.orNext]

/-- **X42**. A result exits successfully exactly when its own report has
matching commitment, valid finalized chain, ready evidence and either a
matching document or none. In each case stdout is the specified JSON for
that report and the corresponding PDF, digest or no-file confirmation. -/
theorem X42_confirmation (e : Evidence) (r : Report) :
    (render (.result e r)).exit = 0 ↔
      r.commitment.matched = true ∧ r.chain.status = .valid ∧
      r.chain.finality = .finalized ∧ r.evidenceReady = true ∧
      ((r.document = some ⟨.pdf, true⟩ ∧
        (render (.result e r)).stdout = resultText .pdfConfirmed r ++ [10]) ∨
       (r.document = some ⟨.digest, true⟩ ∧
        (render (.result e r)).stdout = resultText .digestConfirmed r ++ [10]) ∨
       (r.document = none ∧
        (render (.result e r)).stdout = resultText .confirmedNoFile r ++ [10])) := by
  have success : (render (.result e r)).exit = 0 ↔ Confirmed (outcome r.toResult) := by
    rw [X7_result, X26_exitOf]
    cases outcome r.toResult <;> simp [Confirmed]
  have output {o : Outcome} (h : outcome r.toResult = o) :
      (render (.result e r)).stdout = resultText o r ++ [10] := by
    rw [(X8_result e r).1, h, X8_text]
  rw [success]
  constructor
  · rintro (h|h|h)
    · obtain ⟨d, c, s, f, a⟩ := (outcome_eq_pdfConfirmed_iff _).mp h
      exact ⟨c, s, f, a, .inl ⟨d, output h⟩⟩
    · obtain ⟨d, c, s, f, a⟩ := (outcome_eq_digestConfirmed_iff _).mp h
      exact ⟨c, s, f, a, .inr (.inl ⟨d, output h⟩)⟩
    · obtain ⟨d, c, s, f, a⟩ := (outcome_eq_confirmedNoFile_iff _).mp h
      exact ⟨c, s, f, a, .inr (.inr ⟨d, output h⟩)⟩
  · rintro ⟨c, s, f, a, (⟨d, _⟩|⟨d, _⟩|⟨d, _⟩)⟩
    · exact .inl ((outcome_eq_pdfConfirmed_iff _).mpr ⟨d, c, s, f, a⟩)
    · exact .inr (.inl ((outcome_eq_digestConfirmed_iff _).mpr ⟨d, c, s, f, a⟩))
    · exact .inr (.inr ((outcome_eq_confirmedNoFile_iff _).mpr ⟨d, c, s, f, a⟩))

/-- **X43**. Each call of the counted helper adds exactly one and returns
the result of the requested check or decode on the supplied arguments.
This is about values, not the runtime cost of evaluating them. -/
theorem X43_recover (w : Nat) (op : Recovery) :
    recover w op = (w + 1, match op with
      | .check raw cid s pl => .checked (Transaction.check raw cid s (some pl))
      | .decode raw => .decoded (Transaction.decodeTx raw)) := by
  cases op <;> rfl

/-- **X44**. A refused command prints the fixed diagnostic with its own
refusal code and a newline. The assertion is about the text. Python can
accept some inputs refused here. -/
theorem X44_refusal (why : Refusal) :
    (render (.refused why)).stderr =
      bytesOf "baif-verify-lean: the Python reference has no outcome for this input (" ++
      bytesOf (refusalCode why) ++ bytesOf ")" ++ [10] := by
  rw [← W9]
  rfl

private theorem retained_entries (ps : List (JsonDoc × Json)) {ds : List JsonDoc}
    (h : optAll (ps.map (fun p => listedEntry p.1)) = some ds) :
    ps.map Prod.fst = ds := by
  induction ps generalizing ds with
  | nil => cases h; rfl
  | cons p ps ih =>
    simp only [List.map_cons, listedEntry] at h
    split at h <;> try contradiction
    rw [optAll] at h
    obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    exact congrArg (p.1 :: ·) (ih ht)

/-- **X45**. Every accepted full block retains the complete objects of the
last transactions array in order. At each index the retained slice holds
that value, the listed fields are its fields, and the signed reconstruction
uses the same value, including fields beyond those four. -/
theorem X45_fullEntries {d : JsonDoc} {v : Json} {b : FullBlock} (h : Holds d v)
    (hb : readFullBlock d = .ok b) :
    ∃ xs, v.field (codesOf "transactions") = some (.arr xs) ∧
      b.transactions.length = xs.length ∧
      ∀ (i : Nat) x, b.transactions[i]? = some x →
        ∃ t l, xs[i]? = some t ∧ Holds x t ∧ readListed x = some l ∧
          l.doc = x ∧ listedOf t = some (listedView l) ∧
          signedView l.signed = signedOf t l.hash l.nonce l.type := by
  have hl := full_listed hb
  have hx : ∃ txs, d.field kTransactions = some txs ∧
      txs.mapItems listedEntry = some b.transactions := by
    unfold readFullBlock at hb
    split at hb <;> try contradiction
    split at hb <;> try contradiction
    split at hb <;> try contradiction
    rename_i hm
    split at hb <;> try contradiction
    cases hb
    exact ⟨_, by assumption, hm⟩
  obtain ⟨txs,ht,hm⟩ := hx
  have obj : d.isObject = true := by
    cases e : d.isObject
    · rw [no_field e] at ht; contradiction
    · rfl
  obtain ⟨kvs,rfl⟩ := (doc_isObject h).mp obj
  obtain ⟨_,a,hf,ha⟩ := (doc_field h kTransactions (by decide)).2 _ ht
  cases a <;> try (rw [no_items (show txs.isArray = false from (slice_kinds ha).2.1)] at hm; contradiction)
  rename_i xs
  obtain ⟨ps,rfl,hr,_,hi⟩ := slice_mapItems ha
  rw [hi] at hm
  have hd := retained_entries ps hm
  refine ⟨_, hf, by rw [← hd, List.length_map, List.length_map], ?_⟩
  intro i x he
  obtain ⟨l, hread⟩ := hl x (List.mem_of_getElem? he)
  rw [← hd, List.getElem?_map] at he
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp he
  have holds := hr p (List.mem_of_getElem? hp)
  refine ⟨p.2, l, by rw [List.getElem?_map, hp]; rfl, holds, hread,
    (listed_origin holds hread).1.symm, ?_, signed_spec holds hread⟩
  rw [← X14_listed holds, hread]
  rfl

private theorem script_file (p : List UInt8) (files : List (List UInt8 × ByteArray)) :
    Replay.fileAt p files = (files.find? (fun f => f.1 == p)).map Prod.snd := by
  induction files with
  | nil => rfl
  | cons f fs ih => by_cases e : f.1 = p <;> simp [Replay.fileAt, List.find?, ih, e, beq_eq_false_iff_ne.mpr]

private theorem script_digest (b : ByteArray) : Replay.digestOf b = sha256 b.toList := by
  simpa [Replay.digestOf] using X19 [b]

private theorem script_loop (files : List (List UInt8 × ByteArray)) (seen : ProviderView.View) (n : Nat)
    (s : State) (a : Action) (ans : List (Nat × ByteArray)) (acc : List Event) :
    Replay.eventsLoop files seen n s a ans acc =
      acc.reverse ++ scriptEvents files seen n (s, a) ans := by
  induction n generalizing seen s a ans acc with
  | zero => simp [Replay.eventsLoop, scriptEvents]
  | succ n ih =>
    cases a with
    | finish => simp [Replay.eventsLoop, scriptEvents]
    | ask =>
      cases ans <;> simp [Replay.eventsLoop, scriptEvents, ih]
    | readFile p | hashFile p =>
      cases he : files.find? (fun f => f.1 == p) <;>
        simp [Replay.eventsLoop, scriptEvents, script_file, he, script_digest, ih]

/-- **X46**. A recorded script supplies the files, SHA-256 digests and
answers of scriptEvents. On completion its result fields are a success
marker for completing the replay, the actual exit code, stdout, stderr
and the action trace in that order. With no ending it instead returns
a zero marker, three empty fields, the trace and the outstanding action. -/
theorem X46_replay (sc : Replay.Script) :
    let evs := scriptEvents sc.files ([], []) (sc.answers.length + sc.files.length + 8)
      (start sc.inputs) sc.answers
    Replay.events sc = evs ∧
      Replay.result sc =
        let acts := (trace sc.inputs evs).map (fun pair => Replay.actionField pair.1)
        match run sc.inputs evs with
        | some e =>
          let printed := render e
          [1] :: Rlp.natBytes printed.exit :: printed.stdout :: printed.stderr :: acts
        | none => [0] :: [] :: [] :: [] ::
            (acts ++ [Replay.actionField (Replay.after (start sc.inputs).1 (start sc.inputs).2 evs)]) := by
  have he : Replay.events sc = scriptEvents sc.files ([], []) (sc.answers.length + sc.files.length + 8)
      (start sc.inputs) sc.answers := by
    rw [Replay.events, script_loop]
    rfl
  refine ⟨he, ?_⟩
  dsimp only
  rw [Replay.result, he]
  cases run sc.inputs (scriptEvents sc.files ([], []) (sc.answers.length + sc.files.length + 8)
    (start sc.inputs) sc.answers) <;> rfl

/-- **X47**. After `--rpc` and a plain URL, a single dash names the evidence
and a delimiter `--` allows any following file name. For the dash path the three specific
suffixes `--sha256` without a value, `--search-back=` and `--search-ahead=-1` give the stated
usage errors. -/
theorem X47_options {url : List UInt8} (hu : plain url = true) (file : List UInt8) :
    let cmd := [bytesOf "--rpc", url]
    let path := cmd ++ [bytesOf "-"]
    parseArgs (cmd ++ [bytesOf "--", file]) = .args ⟨file, url, none, none, none, 8, 64⟩ ∧
    parseArgs path = .args ⟨bytesOf "-", url, none, none, none, 8, 64⟩ ∧
    parseArgs (path ++ [bytesOf "--sha256"]) =
      .usage (bytesOf "argument --sha256: expected one argument") ∧
    parseArgs (path ++ [bytesOf "--search-back="]) =
      .usage (bytesOf "argument --search-back: invalid int value: ''") ∧
    parseArgs (path ++ [bytesOf "--search-ahead=-1"]) =
      .usage (bytesOf "--search-back and --search-ahead take 0 to 7200 blocks") := by
  obtain ⟨u,v⟩ := cli_plain hu
  have h (rest : List (List UInt8)) :
      Cli.classifyAll false [] (bytesOf "--rpc" :: url :: rest) =
        (.opt .rpc none false, bytesOf "--rpc") :: (.value, url) ::
          Cli.classifyAll false [] rest := by
    rw [cli_class_cons _ _ (by decide), cli_class_cons _ _ u, v]
    rfl
  simp only [List.cons_append, List.nil_append, parseArgs, h]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **X48**. Help prints the complete argparse text at width 80 to
stdout and leaves stderr empty. -/
theorem X48_help :
    (render .help).stderr = [] ∧ (render .help).stdout =
      bytesOf "usage: baif-verify [-h] --rpc RPC [--pdf PDF | --sha256 SHA256]\n" ++
      bytesOf "                   [--signers SIGNERS] [--search-back N] [--search-ahead N]\n" ++
      bytesOf "                   evidence\n" ++
      bytesOf "\n" ++
      bytesOf "baif-verify: check an exported evidence document against Ethereum without\n" ++
      bytesOf "BAIF.\n" ++
      bytesOf "\n" ++
      bytesOf "positional arguments:\n" ++
      bytesOf "  evidence           the evidence JSON file downloaded from the record\n" ++
      bytesOf "\n" ++
      bytesOf "options:\n" ++
      bytesOf "  -h, --help         show this help message and exit\n" ++
      bytesOf "  --rpc RPC          an Ethereum JSON-RPC URL for the evidence's network, of\n" ++
      bytesOf "                     your choice\n" ++
      bytesOf "  --pdf PDF          the exact file you timestamped: its bytes are hashed\n" ++
      bytesOf "                     here, never opened. Give a nonempty path.\n" ++
      bytesOf "  --sha256 SHA256    nonempty SHA-256 fingerprint in place of the PDF\n" ++
      bytesOf "  --signers SIGNERS  the network's signer history (GET /v1/signers), saved as\n" ++
      bytesOf "                     JSON\n" ++
      bytesOf "  --search-back N    evidence made before finality: blocks searched before the\n" ++
      bytesOf "                     one it names, for a replacement transaction (default 8,\n" ++
      bytesOf "                     at most 7200)\n" ++
      bytesOf "  --search-ahead N   the same, after it (default 64, at most 7200)\n" := by
  refine ⟨rfl, eq_of_beq ?_⟩
  decide +kernel

private theorem config_escape (bs acc : List UInt8) :
    CurlArgs.escapeLoop bs acc = acc.reverse ++
      bs.flatMap (fun b => if b = 34 ∨ b = 92 then [92,b] else [b]) := by
  induction bs generalizing acc with
  | nil => simp [CurlArgs.escapeLoop]
  | cons b bs ih =>
    by_cases e : b = 34 ∨ b = 92 <;> simp only [CurlArgs.escapeLoop, List.flatMap_cons, e, ↓reduceIte,
      ih, List.reverse_cons, List.append_assoc] <;> rfl

/-- **X49**. The shell's configuration contains the supplied URL and
body, escaping quotes and backslashes, each in its own quoted assignment.
The guard excludes controls, space, DEL, quote and backslash in the URL
and NUL, LF, CR and an initial at-sign in the body. -/
theorem X49_request (url body : List UInt8) :
    let quoted := fun (bs : List UInt8) =>
      bs.flatMap (fun b => if b = 34 ∨ b = 92 then [92,b] else [b])
    CurlArgs.config url body =
      bytesOf "url = \"" ++ quoted url ++ [34,10] ++
        bytesOf "data-binary = \"" ++ quoted body ++ [34,10] ∧
    (CurlArgs.carriable url body = true ↔
      (∀ b ∈ url, 32 < b ∧ b ≠ 127 ∧ b ≠ 34 ∧ b ≠ 92) ∧
      (∀ b ∈ body, b ≠ 0 ∧ b ≠ 10 ∧ b ≠ 13) ∧ body.head? ≠ some 64) := by
  dsimp only
  constructor
  · unfold CurlArgs.config CurlArgs.escape
    rw [config_escape, config_escape]
    rfl
  · simp [CurlArgs.carriable, and_assoc]

/-- **X50**. Given `HTTP/1.1 ` followed by three ASCII digits, a space and any
reason bytes, `statusOf` returns the decimal value of those digits. Only space and tab satisfy
`isBlank`. The read limit equals 32 MiB plus 64 KiB. -/
theorem X50_status (a b c : UInt8) (ha : 48 ≤ a ∧ a ≤ 57) (hb : 48 ≤ b ∧ b ≤ 57)
    (hc : 48 ≤ c ∧ c ≤ 57) (reason : List UInt8) :
    CurlArgs.statusOf (bytesOf "HTTP/1.1 " ++ [a,b,c,32] ++ reason) =
      some ((a.toNat - 48) * 100 + (b.toNat - 48) * 10 + (c.toNat - 48)) ∧
    (∀ d, CurlArgs.isBlank d = true ↔ d = 32 ∨ d = 9) ∧ CurlArgs.readLimit = 33619968 := by
  refine ⟨?_, by simp [CurlArgs.isBlank], rfl⟩
  change CurlArgs.statusOf (72 :: 84 :: 84 :: 80 :: 47 :: 49 :: 46 :: 49 :: 32 :: a :: b :: c :: 32 :: reason) = _
  simp [CurlArgs.statusOf, CurlArgs.afterBlank, CurlArgs.isDigit, ha, hb, hc]

private theorem line_bound (b : ByteArray) (fuel i e : Nat) (h : CurlArgs.lineEnd b fuel i = some e) :
    i ≤ e ∧ e < i + fuel := by
  induction fuel generalizing i with
  | zero => contradiction
  | succ n ih =>
    rw [CurlArgs.lineEnd] at h
    split at h <;> try contradiction
    split at h
    · cases h; omega
    · have := ih _ h
      omega

/-- **X51**. Every successful `headersFrom` returns a next position at most
102400. At a blank line ending at `e`, given positive fuel and successful `withPending` on the
supplied accumulator and pending field, the result is that operation's list reversed and
position `e + 1`. How the accumulator was built is outside this statement. -/
theorem X51_headers (b : ByteArray) (fuel i : Nat) (pending : Option (List UInt8))
    (acc : List (List UInt8 × List UInt8)) :
    (∀ hs next, CurlArgs.headersFrom b fuel i pending acc = some (hs, next) → next ≤ 102400) ∧
    (∀ e fields, CurlArgs.lineEnd b (102400 - i) i = some e → CurlArgs.lineAt b i e = [] →
      CurlArgs.withPending acc pending = some fields →
      CurlArgs.headersFrom b (fuel + 1) i pending acc = some (fields.reverse, e + 1)) := by
  constructor
  · induction fuel generalizing i pending acc with
    | zero => simp [CurlArgs.headersFrom]
    | succ n ih =>
      intro hs next h
      rw [CurlArgs.headersFrom] at h
      split at h <;> try contradiction
      rename_i e he
      split at h
      · split at h <;> try contradiction
        cases h
        have hb := line_bound _ _ _ _ he
        unfold CurlArgs.headerLimit at hb
        omega
      · split at h <;> split at h <;> try contradiction
        all_goals exact ih _ _ _ _ _ h
  · intro e fields he hline hf
    rw [CurlArgs.headersFrom]
    simp only [CurlArgs.headerLimit, he, hline, hf]

/-- **X52**. After a parsed final status and accepted framing the recorded
reader returns precisely the bytes after the headers. On a successful curl
exit with an in-bound size suffix matching that body, the live reader returns
it unchanged. -/
theorem X52_body (out : ByteArray) (fuel i : Nat) :
    (∀ e status hs start,
      CurlArgs.lineEnd out (CurlArgs.headerLimit - i) i = some e →
      CurlArgs.statusOf (CurlArgs.lineAt out i e) = some status → 200 ≤ status →
      CurlArgs.headersFrom out (out.size - e) (e + 1) none [] = some (hs, start) →
      CurlArgs.framingOk hs none false = true →
      CurlArgs.replyFrom out (fuel + 1) i = .reply status hs (out.extract start out.size)) ∧
    (∀ stop status hs (body : ByteArray),
      CurlArgs.bodySize out 9 out.size 1 0 = some (stop, body.size) →
      stop ≤ 33619968 → body.size ≤ 33554432 →
      CurlArgs.replyOf 0 (out.extract 0 stop) = .reply status hs body →
      CurlArgs.liveReply 0 out = .reply status hs body) := by
  constructor
  · intro e status hs start he hstatus h200 hheaders hf
    rw [CurlArgs.replyFrom]
    simp only [he, hstatus, hheaders, hf]
    split <;> try simp_all <;> omega
  · intro stop status hs body he hstop hb hreply
    have hl : CurlArgs.readLimit = 33619968 := rfl
    have ha : answerCap = 33554432 := rfl
    simp [CurlArgs.liveReply, he, hl, ha, hreply, Nat.not_lt.mpr hb, Nat.not_lt.mpr hstop]

private theorem surrogate_fold (cs : List Nat) :
    cs.foldlM (fun (w : Unit) c => if 0xD800 ≤ c && c < 0xE000 then none else some w) () =
      if cs.any (fun c => 0xD800 ≤ c && c < 0xE000) then none else some () := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : 0xD800 ≤ c ∧ c < 0xE000
    · simp [h]
    · simpa [h] using ih

/-- **X53**. The first-error check for an unpaired surrogate in a member
name covers the entire surrogate range in any key of the decoded object. -/
theorem X53_key {d : JsonDoc} {xs} (h : Holds d (.obj xs)) :
    Ev.surrogateKey d =
      xs.any (fun kv => kv.1.any (fun c => 0xD800 ≤ c && c < 0xE000)) := by
  obtain ⟨ps,rfl,hr,hm⟩ := member_slices h
  unfold Ev.surrogateKey
  rw [hm]
  clear hm h
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hp,ht⟩ := List.forall_mem_cons.mp hr
    specialize ih ht
    simp only [List.foldlM_cons, slice_foldStr hp.1, strOf, Option.bind_some,
      surrogate_fold, List.map_cons, List.any_cons]
    cases hs : p.2.1.any (fun c => 0xD800 ≤ c && c < 0xE000)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      exact ih
    · rfl

/-- **X54**. If the earlier field checks succeed and the opening is
missing, the command reports that field before any later field errors. -/
theorem X54_opening (d : JsonDoc) (obj : Ev.modelPre [] d = none)
    (kind : Ev.leafWhere [] d Ev.fPackageKind true false (fun x => (Ev.kindOf x).isSome) = none)
    (protocol : Ev.leafWhere [] d Ev.fProtocol false false (fun x => x.strEq Ev.tProtocol) = none)
    (domain : Ev.leafWhere [] d Ev.fCommitmentDomain false false (fun x => x.strEq Ev.tDomain) = none)
    (digest : Ev.leafWhere [] d Ev.fDocumentSha256 true false (fun x => (Ev.hex32 x).isSome) = none)
    (missing : d.field (bytesOf "opening") = none) :
    validateEvidence d = .error (bytesOf "opening") := by
  have hk : Ev.keyed d Ev.fOpening = none := by
    change d.field Ev.fOpening.camel = none at missing
    have hs : d.field Ev.fOpening.snake = none := missing
    simp [Ev.keyed, missing, hs]
  have bad : Ev.req d Ev.fOpening Ev.hex32 = none := by simp [Ev.req, Ev.fieldVal, hk]
  have no : Ev.evidenceOf d = none := by
    rw [Ev.evidenceOf, bad]
    split
    · split <;> first | contradiction | rfl
    · rfl
  have err : Ev.leafWhere [] d Ev.fOpening true false (fun x => (Ev.hex32 x).isSome) =
      some (bytesOf "opening") := by
    rw [Ev.leafWhere, hk]
    rfl
  rw [validateEvidence, no]
  simp only [Ev.receiptWhere, obj, kind, protocol, domain, digest, err, Ev.orNext]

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

private theorem agrees_iff (x y : Observation) :
    agrees x y = true ↔ Compatible x y := by
  unfold agrees Compatible
  simp only [Bool.and_eq_true]
  apply and_congr
  · generalize location x = a, location y = b
    cases a <;> cases b <;> simp <;> grind
  · cases x <;> cases y <;> simp <;> grind

private theorem slots_iff (xs : ByteArray) (tx : Hash) (allowed : Option Nat) :
    slotsAgree xs tx allowed (xs.size / 32) = true ↔ OnlySlot xs tx allowed := by
  unfold OnlySlot
  generalize xs.size / 32 = n
  induction n with
  | zero => simp [slotsAgree]
  | succ n ih =>
    rw [slotsAgree, Bool.and_eq_true, ih]
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
    constructor
    · rintro ⟨last, rest⟩ j hj ht
      by_cases he : j = n
      · subst j
        exact last.resolve_right (fun hne => hne ht)
      · exact rest j (by omega) ht
    · intro hall
      refine ⟨?_, fun j hj => hall j (by omega)⟩
      by_cases hn : allowed = some n
      · exact .inl hn
      · exact .inr fun ht => hn (hall n (by omega) ht)

private theorem includes_iff (q : Question) (d : JsonDoc) (x y : Observation) :
    includesReceipt q d x y = true ↔ ReceiptIndex q d x y := by
  cases x <;> cases y <;> try simp [includesReceipt, ReceiptIndex]
  case block.receipt n b fee f xs tx r =>
    cases b <;> cases xs <;> cases r <;> simp [slots_iff] <;> grind
  case receipt.receipt tx r ty s =>
    cases r <;> cases s <;> simp <;> grind
  rename_i tx r n b fee f xs
  cases r <;> cases b <;> try simp
  apply and_congr
  · cases xs <;> simp [slots_iff]
  · cases q <;> try simp
    rename_i tag full
    cases full
    · cases hb : readBlock d <;> simp <;> grind
    · cases hb : readFullBlock d <;> simp <;> grind

private theorem other_iff (seen : History) (x y : Observation) :
    otherAttempt seen (hasReceipt seen) x y = true ↔ OtherAttempt seen x y := by
  cases x <;> cases y <;> try simp [otherAttempt, OtherAttempt]
  case receipt.receipt tx r ty s =>
    cases r <;> cases s <;> simp [List.all_eq_true]
    apply forall_congr'
    intro old
    apply forall_congr'
    intro _
    cases old with
    | block _ _ _ _ xs => cases xs <;> simp [slots_iff]
    | receipt => simp
  case receipt.block tx r n b fee f xs =>
    cases r <;> cases xs <;> simp only [Bool.or_eq_true, slots_iff]
    have eq : hasReceipt seen = true ↔
        ∃ old ∈ seen, match old with
          | .receipt _ (some _) => True
          | _ => False := by
      rw [hasReceipt, List.any_eq_true]
      apply exists_congr
      intro old
      cases old with
      | block => simp
      | receipt _ facts => cases facts <;> simp
    constructor
    · intro h old hm hr
      have yes := eq.mpr ⟨old, hm, hr⟩
      simpa [yes] using h
    · intro hall
      cases h : hasReceipt seen with
      | false => exact .inl rfl
      | true =>
        obtain ⟨old, hm, hr⟩ := eq.mp h
        exact .inr (hall old hm hr)

/-- A1. Both block formats use SHA-256 of the transaction hashes in list order.
Hash collisions and the accuracy of the node are outside this statement. -/
theorem A1_digest (full : Bool) (xs : List JsonDoc) :
    txDigest full xs =
      sha256 (xs.map (fun x => (if full then hash32At x kHash else hash32 x).getD [])).flatten := by
  let chunks := xs.map (fun x =>
    ByteArray.mk ((if full then hash32At x kHash else hash32 x).getD []).toArray)
  have h := Sha256Stream.final_foldl_update chunks
  simpa [txDigest, chunks, List.foldl_map, Function.comp_def, Checker.ByteArray.toList_eq_data] using h

/-- A1. With a successful receipt and the exact inclusion, these are all
the conditions on the two heads for a valid finality test. Both must
cover the inclusion. The second can lag by one block. -/
theorem A1_heads (env : FreshEnv) (b a : Nat) (h k : List UInt8) (r : Receipt) (blk : Block)
    (hr : r.txHash = env.txHash) (hs : r.status = 1) (hn : r.blockNumber = env.number)
    (hh : r.blockHash = env.blockHash) (hi : r.transactionIndex = env.index)
    (hb : blk.number = env.number) (hk : blk.hash = env.blockHash) (ht : blk.txAt env.index = some env.txHash) :
    freshVerdict env (some (b,h)) (some r) (some blk) (some (a,k)) = .valid blk ↔
      env.number ≤ b ∧ env.number ≤ a ∧ b ≤ a + 1 ∧ (a = b → k = h) := by
  simp only [freshVerdict, hr, hs, hn, hh, hi, hb, hk, ht]
  repeat' split
  all_goals simp_all <;> grind

/-- A1. A block reply in either form contributes the returned height, hash,
time, ordered transaction digest and base fee. Both block forms also retain
the transaction hashes in order. A receipt contributes all its
fields under the requested hash. A2 checks the returned hash. -/
theorem A1_observe (d : JsonDoc) (tag : BlockTag) (tx : List UInt8) :
    (∀ b, readBlock d = .ok b → observe (.block tag false) d =
      some (.block b.number (some (b.hash, b.timestamp, txDigest false b.transactions))
        (quantityAt d kBaseFeePerGas) (match tag with | .finalized => true | _ => false)
        (some (b.transactions.foldl (fun buf t => ((hash32 t).getD []).foldl ByteArray.push buf)
          ByteArray.empty)))) ∧
    (∀ b, readFullBlock d = .ok b → observe (.block tag true) d =
      some (.block b.number (some (b.hash, b.timestamp, txDigest true b.transactions))
        (quantityAt d kBaseFeePerGas) (match tag with | .finalized => true | _ => false)
        (some (b.transactions.foldl (fun buf t => ((hash32At t kHash).getD []).foldl ByteArray.push buf)
          ByteArray.empty)))) ∧
    (∀ r, readReceipt d = .ok r → observe (.receipt tx) d =
      some (.receipt tx (some (r.blockNumber, r.blockHash, r.transactionIndex, r.status,
        (quantityAt d kGasUsed).getD 0, (quantityAt d kEffectiveGasPrice).getD 0)))) ∧
    (d.isNull = true → observe (.receipt tx) d = some (.receipt tx none) ∧
      ∀ n full, observe (.block (.num n) full) d = some (.block n none none false none)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    have hn : d.isNull = false := by
      cases h : d.isNull
      · rfl
      · simp [readBlock, h] at hb
    cases tag <;> simp [observe, hn, hb, blockFact, packed]
  · intro b hb
    have hn : d.isNull = false := by
      cases h : d.isNull
      · rfl
      · simp [readFullBlock, h] at hb
    cases tag <;> simp [observe, hn, hb, blockFact, packed]
  · intro r hr
    simp [observe, hr]
  · intro hn
    simp [observe, readReceipt, hn]

/-- A2. The question check fails exactly on a returned identifier
that differs from the one requested. -/
theorem A2_question (q : Question) (d : JsonDoc) :
    answers q d = false ↔ WrongReply q d := by
  cases q
  case chainId | nonce => simp [answers, WrongReply]
  case block tag full =>
    cases tag <;> cases hn : d.isNull <;> cases he : quantityAt d kNumber <;> simp [answers, WrongReply, hn, he]
  case receipt =>
    cases hn : d.isNull <;> cases he : hash32At d kTransactionHash <;> simp [answers, WrongReply, hn, he]

/-- A1 and A2. The check passes a result through exactly when it answers the
question and agrees with every observation. It keeps the entire earlier history
and adds the new fact. All other results give an unusable answer. -/
theorem A1_history (seen : History) (q : Question) (d : JsonDoc) :
    let ok := ¬ WrongReply q d ∧ ∀ x, observe q d = some x → ∀ old ∈ seen,
      (Compatible old x ∧ ReceiptIndex q d old x) ∧ OtherAttempt seen old x
    (ok → checkedAnswer seen q (.result d) =
      ((observe q d).toList ++ seen, .result d)) ∧
    (¬ ok → checkedAnswer seen q (.result d) = (seen, .unreachable)) := by
  simp only [← A2_question, ← agrees_iff, ← includes_iff, ← other_iff, checkedAnswer]
  cases ha : answers q d <;> cases hx : observe q d <;> simp [List.all_eq_true, and_assoc]

/-- A1 and A2. At any consumed position a wrong identifier or a contradiction
ends verification there with chain status unavailable. -/
theorem A1_unavailable {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {k : Nat}
    {seen : History} {q : Question} {d : JsonDoc}
    (hq : (verifyRun e doc st back ahead now ans).questions[k]? = some q)
    (ha : ans[k]? = some (checkedAnswer seen q (.result d)).2)
    (bad : WrongReply q d ∨ ∃ x old, observe q d = some x ∧ old ∈ seen ∧
        (¬ Compatible old x ∨ ¬ ReceiptIndex q d old x ∨ ¬ OtherAttempt seen old x)) :
    k + 1 = (verifyRun e doc st back ahead now ans).questions.length ∧
    ∃ r w, verifyRun e doc st back ahead now ans = .done r (verifyRun e doc st back ahead now ans).questions w ∧
      r.chain.status = .unavailable ∧ r.chain.reason = some .providerUnreachable := by
  have no : checkedAnswer seen q (.result d) = (seen, .unreachable) := by
    apply (A1_history seen q d).2
    rintro ⟨right, ok⟩
    rcases bad with h | ⟨x,old,hx,ho,hbad⟩
    · exact right h
    · obtain ⟨⟨hc,hi⟩,ha'⟩ := ok x hx old ho
      exact hbad.elim (· hc) (fun h => h.elim (· hi) (· ha'))
  rw [no] at ha
  exact R9a (List.getElem?_eq_some_iff.mp hq).choose (.inl ha)

/-- A1. Once location finds a candidate, the remaining checked candidates
are excluded. Each must be absent in every earlier and later packed list.
The history check still runs on each answer. -/
theorem A1_siblings (view : View) (s : State) (q : Question) (a : Answer) :
    (∀ url e v w l c rest r d b, s.phase = .verify url e v → v.stage = .locate w l →
      l.stage = .byBlock c rest r → Chain.readBlock d = .ok b → b.hash = r.blockHash →
      b.txAt r.transactionIndex = some c.hash → skipped s (.result d) = rest.map Cand.hash) ∧
    (let pair := checkedAnswer view.1 q a
     let excluded := skipped s pair.2 ++ view.2
     let ok := ∀ tx ∈ excluded, ∀ old ∈ pair.1, match old with
       | .block _ _ _ _ (some xs) => OnlySlot xs tx none
       | _ => True
     (ok → checkSiblings view s q a = ((pair.1, excluded), pair.2)) ∧
     (¬ ok → checkSiblings view s q a = (view, .unreachable))) := by
  constructor
  · intro url e v w l c rest r d b hs hv hl hd hb ht
    simp [skipped, hs, hv, hl, hd, hb, ht]
  · simp only [checkSiblings, List.all_eq_true]
    split
    · rename_i h
      refine ⟨fun _ => rfl, fun no => absurd ?_ no⟩
      intro tx hx old ho
      specialize h tx hx old ho
      cases old with
      | receipt => trivial
      | block _ _ _ _ xs => cases xs <;> simp_all only [slots_iff]
    · rename_i h
      refine ⟨fun ok => absurd ?_ h, fun _ => rfl⟩
      intro tx hx old ho
      specialize ok tx hx old ho
      cases old with
      | receipt => rfl
      | block _ _ _ _ xs => cases xs <;> simp_all only [slots_iff]

/-- A8 and A9. A missing block, including either head, always means a
provider gap. With all blocks present a missing receipt means pruned.
The block must supply the receipt's list entry when their hashes agree.
With consistent heads and the first below the target, only a matching
inclusion gives not_final. An orphan and a gap cannot refute an anchor. -/
theorem A9_priority (env : FreshEnv) (before after : Head) (rc : Option Receipt)
    (blk : Option Block) :
    (before = none ∨ after = none ∨ blk = none →
      freshVerdict env before rc blk after = .verdict ⟨.unavailable, .providerUnreachable⟩) ∧
    (∀ b h a k t,
      freshVerdict env (some (b,h)) none (some t) (some (a,k)) = .verdict ⟨.unavailable, .pruned⟩) ∧
    (∀ (r : Receipt) (t : Block), r.blockHash = t.hash → t.txAt r.transactionIndex = none →
      freshVerdict env before (some r) (some t) after = .verdict ⟨.unavailable, .providerUnreachable⟩) ∧
    (∀ b h a k (t : Block) (r : Receipt), b ≤ a + 1 → (a = b → k = h) → b < env.number →
      freshVerdict env (some (b,h)) (some r) (some t) (some (a,k)) =
        if r.blockHash = t.hash ∧ t.txAt r.transactionIndex = none then .verdict ⟨.unavailable, .providerUnreachable⟩
        else if t.number = env.number ∧ r.txHash = env.txHash ∧ r.blockNumber = env.number ∧
            r.blockHash = env.blockHash ∧ r.transactionIndex = env.index ∧ t.hash = env.blockHash ∧
            t.txAt env.index = some env.txHash then .verdict ⟨.unavailable, .notFinal⟩
        else .verdict ⟨.unavailable, .inconsistentView⟩) ∧
    (∀ b h a k (r : Receipt) (t : Block), r.blockHash ≠ t.hash → t.hash = env.blockHash →
      t.number = env.number → r.txHash = env.txHash → t.txAt env.index = none →
      freshVerdict env (some (b,h)) (some r) (some t) (some (a,k)) =
        .verdict ⟨.unavailable, .inconsistentView⟩) := by
  refine ⟨?_,fun _ _ _ _ _ => rfl,?_,?_,?_⟩
  · cases before <;> cases after <;> cases blk <;> simp [freshVerdict]
  · intro r t hh ht
    cases before <;> cases after <;> simp [freshVerdict, hh, ht]
  · intro b h a k t r hl hs hb
    have ok : ¬ (a + 1 < b ∨ (a = b ∧ k ≠ h)) := by
      rintro (lt | ⟨he,ne⟩)
      · omega
      · exact ne (hs he)
    simp [freshVerdict, ok, hb]
  · intro b h a k r t hne ht hn hr gap
    rw [ht] at hne
    simp [freshVerdict, hne, ht, hn, hr, gap]

/-- A7. An empty value in either spelling of either option stops the
command before even the evidence file. Any earlier plain arguments
with no immediate parse error are allowed. The tail is arbitrary. -/
theorem A7_empty (pre : List ArgItem) (pdf joined : Bool) (tail : List (List UInt8))
    (now : Moment) (events : List Event)
    (hok : pre.all (fun it => it.valuePlain && it.numberOk) = true)
    (hex : ¬ ((lastOpt pre .pdf).isSome = true ∧ (lastOpt pre .sha256).isSome = true))
    (hs : firstStop pre = none) :
    let item := ArgItem.opt (if pdf then .pdf else .sha256) [] joined
    let i : Inputs := ⟨argvOf pre ++ (item.tokens ++ tail), now⟩
    let err := Ending.usage (ReportContract.emptyDocument pdf)
    run i events = some err ∧ trace i events = [] ∧
      (render err).exit = 2 ∧ (render err).stdout = [] := by
  let item := ArgItem.opt (if pdf then .pdf else .sha256) [] joined
  have plainItem : item.valuePlain = true := by cases joined <;> rfl
  have he := cli_prefix pre (item.tokens ++ tail) hok hex (cli_noDash plainItem _)
  rw [hs] at he
  dsimp only at he
  unfold item at he plainItem
  rw [cli_option _ _ _ _ _ plainItem] at he
  have hp : parseArgs (argvOf pre ++ (item.tokens ++ tail)) =
      .usage (ReportContract.emptyDocument pdf) := by
    unfold item parseArgs
    rw [he]
    cases pdf <;> rfl
  unfold item at hp
  simp only [run, trace, start, hp, finishWith, runFrom, traceFrom, traceAcc, List.reverse_nil]
  exact ⟨trivial,trivial,rfl,rfl⟩

/-- A7. For every command result the report has no document exactly
when both options were omitted. In particular a no-file confirmation
requires both omissions. No assumption about successful file reads. -/
theorem A7_run {i : Inputs} {a : Args} {evs : List Event} {e : Evidence} {r : Report}
    (ha : parseArgs i.argv = .args a) (hr : run i evs = some (.result e r)) :
    (r.document = none ↔ a.pdf = none ∧ a.sha256 = none) ∧
    (outcome r.toResult = .confirmedNoFile → a.pdf = none ∧ a.sha256 = none) := by
  let yields (z : State × Action) (doc : Option Document) :=
    ∀ es, runFrom z.1 z.2 es = some (.result e r) → (r.document = none ↔ doc = none)
  have beginV (v doc st) : yields (beginVerify i a v doc st) doc := by
    intro es he
    obtain ⟨_,_,_,_,hv⟩ := rv_begin_result i a v doc st es he
    exact (report_inputs hv).1
  have val (j doc sj) : yields (validateThen i a j doc sj) doc := by
    unfold validateThen
    repeat' first | exact beginV _ _ _ | split | simp [yields, finishWith, runFrom]
  have docStep (j doc) : yields (afterDocument i a j doc) doc := by
    unfold afterDocument
    split
    · split
      · simp [yields, finishWith, runFrom]
      intro es
      cases es with
      | nil => intro he; contradiction
      | cons ev es =>
        simp only [runFrom, step]
        repeat' first | exact val _ _ _ es | split | simp [finishWith, runFrom]
    · exact val _ _ _
  have main : r.document = none ↔ a.pdf = none ∧ a.sha256 = none := by
    simp only [run, start, ha] at hr
    cases evs with
    | nil => contradiction
    | cons ev es =>
      simp only [runFrom, step] at hr
      split at hr <;> try solve | simp [finishWith, runFrom] at hr
      split at hr <;> try solve | simp [finishWith, runFrom] at hr
      rename_i j hj
      simp only [afterEvidence] at hr
      cases hp : a.pdf <;> simp only [hp] at hr
      · cases ht : a.sha256 <;> simp only [ht] at hr
        · simpa [hp, ht] using docStep j none es hr
        · split at hr <;> try solve | simp [finishWith, runFrom] at hr
          simpa [hp, ht] using docStep j (some ⟨.digest, _⟩) es hr
      · cases es with
        | nil => contradiction
        | cons ev es =>
          simp only [runFrom, step] at hr
          split at hr <;> try solve | simp [finishWith, runFrom] at hr
          simpa [hp] using docStep j (some ⟨.pdf, _⟩) es hr
  exact ⟨main, fun h => main.mp ((outcome_eq_confirmedNoFile_iff _).mp h).1⟩

/-- A4. With any document input, the empty file name and a scanned JSON null
both give a usage error before any question. -/
theorem A4_signers (i : Inputs) (a : Args) (j : JsonDoc) (doc : Option Document) :
    (a.signers = some [] → afterDocument i a j doc = finishWith i
      (.usage (bytesOf "--signers needs a file name. The name is empty."))) ∧
    (∀ p b js, a.signers = some p → p ≠ [] → scanJson .file b = some js → Holds js .null →
      afterDocument i a j doc = (⟨i, .signers a j doc⟩, .readFile p) ∧
      step ⟨i, .signers a j doc⟩ (.file (.bytes b)) = finishWith i
        (.usage (bytesOf "--signers needs a signer history. The file contains null."))) := by
  constructor
  · intro h
    rw [afterDocument, h]
    rfl
  · intro p b js h hp hs hn
    have ht : js.isNull = true := (doc_isNull hn).mpr rfl
    simp only [afterDocument, h, hp, ↓reduceIte, step, hs, ht]
    exact ⟨trivial, rfl⟩

/-- A4. Reading an explicit history for a sender cannot yield no history. -/
theorem A4_provided (d : JsonDoc) (cid sender : List UInt8) :
    signerStarts d cid sender ≠ .ok none := by
  unfold signerStarts
  repeat' split
  all_goals simp

/-- A4. If the arguments specify a signer file and the command gives a
valid chain result, the trace records that file's bytes. The history
read from them gives a start for this sender on this network by the
recorded time. No assumption that the file steps succeeded is needed. -/
theorem A4_run {i : Inputs} {a : Args} {evs : List Event} {e : Evidence} {r : Report}
    {p : List UInt8} (ha : parseArgs i.argv = .args a) (hp : a.signers = some p)
    (hr : run i evs = some (.result e r)) (hv : r.chain.status = .valid) :
    p ≠ [] ∧ ∃ b js t starts us ts,
      (.readFile p, .file (.bytes b)) ∈ trace i evs ∧
      scanJson .file b = some js ∧ js.isNull = false ∧ e.transaction = some t ∧
      signerStarts js e.network.chainId t.sender = .ok (some starts) ∧
      StatedTime.aware us ∈ starts ∧ r.chain.recordedTime = some ts ∧ us ≤ (ts : Int) := by
  obtain ⟨_,_,_,_,_,_,_,hverify⟩ := run_result_of hr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,t,_,_,_,_,_,ht,_⟩ := R8 hverify hv
  let yields (z : State × Action) := ∀ es, runFrom z.1 z.2 es = some (.result e r) →
    p ≠ [] ∧ ∃ b js starts us ts,
      (.readFile p, .file (.bytes b)) ∈ traceFrom z.1 z.2 es ∧
      scanJson .file b = some js ∧ js.isNull = false ∧
      signerStarts js e.network.chainId t.sender = .ok (some starts) ∧
      StatedTime.aware us ∈ starts ∧ r.chain.recordedTime = some ts ∧ us ≤ (ts : Int)
  have refused (why : Refusal) : yields (finishWith i (.refused why)) := by
    simp [yields, finishWith, runFrom]
  have file (s : State) (act : Action) (hf : (∃ q, act = .readFile q) ∨ (∃ q, act = .hashFile q))
      (next : ∀ ev, yields (step s ev)) : yields (s,act) := by
    intro es
    rcases hf with ⟨q,rfl⟩ | ⟨q,rfl⟩ <;> cases es with
    | nil => intro he; contradiction
    | cons ev es =>
      intro he
      obtain ⟨hne,b,js,starts,us,ts,hm,rest⟩ := next ev es he
      exact ⟨hne,b,js,starts,us,ts,by rw [cli_trace_cons]; exact List.mem_cons_of_mem _ hm,rest⟩
  have docStep (j doc) : yields (afterDocument i a j doc) := by
    simp only [afterDocument, hp]
    split
    · simp [yields, finishWith, runFrom]
    rename_i hne
    intro es he
    cases es with
    | nil => contradiction
    | cons ev es =>
      simp only [runFrom, step] at he
      cases ev with
      | digest | answer => simp [finishWith, runFrom] at he
      | file v =>
        cases v with
        | failed => simp [finishWith, runFrom] at he
        | bytes b =>
          cases hscan : scanJson .file b with
          | none => simp [hscan, finishWith, runFrom] at he
          | some js =>
            cases hn : js.isNull <;> simp [hscan, hn, validateThen, finishWith, runFrom] at he
            cases hj : validateEvidence j with
            | error => simp [hj, runFrom] at he
            | ok ev =>
              cases htx : ev.transaction with
              | none =>
                simp only [hj, htx] at he
                obtain ⟨rfl,_⟩ := rv_begin_result i a ev doc none es he
                simp [ht] at htx
              | some tx =>
                cases hs : signerStarts js ev.network.chainId tx.sender with
                | error => simp [hj, htx, hs, runFrom] at he
                | ok st =>
                  simp only [hj, htx, hs] at he
                  obtain ⟨rfl,ans,qs,w,hvfy⟩ := rv_begin_result i a ev doc st es he
                  obtain rfl := Option.some.inj (htx.symm.trans ht)
                  cases st with
                  | none => exact (A4_provided _ _ _ hs).elim
                  | some starts =>
                    obtain ⟨us,ts,hs',hts,hle⟩ := X21_valid hvfy hv
                    exact ⟨hne,b,js,starts,us,ts,by rw [cli_trace_cons]; exact List.mem_cons_self,hscan,hn,hs,hs',hts,hle⟩
  have evidence (j) : yields (afterEvidence i a j) := by
    simp only [afterEvidence]
    split
    · apply file _ _ (.inr ⟨_,rfl⟩)
      intro ev
      simp only [step]
      split
      · exact docStep _ _
      · exact refused _
    · repeat' first | exact docStep _ _ | exact refused _ | split
  have initial : yields (start i) := by
    rw [start, ha]
    apply file _ _ (.inl ⟨_,rfl⟩)
    intro ev
    simp only [step]
    repeat' first | exact evidence _ | exact refused _ | split
  obtain ⟨hne,b,js,starts,us,ts,hm,hscan,hn,hs,rest⟩ := initial evs hr
  exact ⟨hne,b,js,t,starts,us,ts,hm,hscan,hn,ht,hs,rest⟩

/-- A5. For a replacement the entire note names only the new hash. -/
theorem A5_replacement (e : Evidence) (r : Report) (h : List UInt8) (tx : SignedTx) (inc : Inclusion)
    (early : e.rawEarly = true) (finality : r.chain.finality ≠ .noInclusion)
    (ht : e.transaction = some tx) (hi : e.inclusion = some inc)
    (hh : r.chain.transactionHash = some h) (diff : h ≠ tx.hash) :
    Render.note e r =
      bytesOf " The transaction hash is different. The new hash is 0x" ++ hexEncode h ++ bytesOf "." := by
  rw [BProof.note_eq]
  simp [note, early, finality, ht, hi, hh, diff]

end Checker.ChainRequirements
