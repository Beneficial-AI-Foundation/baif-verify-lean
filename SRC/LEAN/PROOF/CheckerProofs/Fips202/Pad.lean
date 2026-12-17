/-
B7 (`PadStatement`, Statements.lean). Our padding (`pad`: the byte 0x01,
zeros, the byte 0x80, or the one byte 0x81) has the bits of pad10*1(1088, 8·|m|) (FIPS 202
Algorithm 9: 1, 0^j, 1), as lists of bits.

- `bits_toSpecBytes`: the specification's bits of a byte string (`bytesToBits`, least significant
  bit first, §B.1) are the bits of each byte in turn (`byteBits`), as a list.
- `flatMap_pad`: the bits of `pad r` are `1, 0^(8(136 - r) - 2), 1`.
- `padLen_j_eq`: the specification's `j = (-(8|m|) - 2) mod 1088` is `8(136 - r) - 2` with
  `r = |m| mod 136` (by `omega` on `Int`).
Core Lean only: no Mathlib.
-/
module

public import PROOF.CheckerProofs.Fips202.Statements
public import PROOF.Checker.KeccakLemmas

@[expose] public section

namespace CheckerProofs.Fips202

open Spec.SHA3
open Spec (𝔹 bytesToBits bitsToBytes)
open scoped Spec.Notations
open Checker.Keccak (pad zeros)

/-! ## Bit strings as lists -/

/-- The specification's concatenation `‖` (`Vector.append`) on lists: the first, then the second. -/
theorem vappend_toList {a c : Nat} (u : Vector Bool a) (v : Vector Bool c) :
    (u ‖ v).toList = u.toList ++ v.toList :=
  Vector.toList_append

/-- pad10*1 as a list: `1`, then `j` zeros, then `1`. -/
theorem pad101_toList (x n : Nat) :
    («pad10*1» x n).toList = true :: (List.replicate (padLen.j x n) false ++ [true]) := by
  rw [«pad10*1», vappend_toList, vappend_toList, Vector.toList_replicate]
  rfl

/-- The specification's `j` for rate 1088 and a message of `8 n` bits: `8 (136 - n mod 136) - 2`. -/
theorem padLen_j_eq (n : Nat) : padLen.j 1088 (8 * n) = 8 * (136 - n % 136) - 2 := by
  simp only [padLen.j]
  omega

/-! ## Bytes as bits -/

/-- The eight bits of a byte, least significant first (FIPS 202 §B.1). -/
def byteBits (b : UInt8) : List Bool := List.ofFn fun j : Fin 8 => b.toBitVec.toNat.testBit j

theorem length_byteBits (b : UInt8) : (byteBits b).length = 8 := by
  simp [byteBits]

theorem getElem?_byteBits (b : UInt8) (j : Nat) (h : j < 8) :
    (byteBits b)[j]? = some (b.toBitVec.toNat.testBit j) := by
  simp only [byteBits, List.getElem?_ofFn, h, ↓reduceDIte]

theorem length_flatMap_byteBits (m : List UInt8) : (m.flatMap byteBits).length = 8 * m.length := by
  induction m with
  | nil => rfl
  | cons b m ih => simp only [List.flatMap_cons, List.length_append, length_byteBits, ih,
      List.length_cons]; omega

/-- Bit `i` of the bits of a byte string is bit `i mod 8` of byte `i / 8`. -/
theorem getElem?_flatMap_byteBits (m : List UInt8) (i : Nat) :
    (m.flatMap byteBits)[i]? = m[i / 8]?.map fun b => b.toBitVec.toNat.testBit (i % 8) := by
  induction m generalizing i with
  | nil => simp
  | cons b m ih =>
    rw [List.flatMap_cons]
    by_cases hi : i < 8
    · rw [List.getElem?_append_left (by rw [length_byteBits]; exact hi), getElem?_byteBits _ _ hi,
        Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
      simp
    · rw [List.getElem?_append_right (by rw [length_byteBits]; omega), length_byteBits, ih,
        show i / 8 = (i - 8) / 8 + 1 by omega, show (i - 8) % 8 = i % 8 by omega]
      simp

/-- The specification's bits of our bytes (`bytesToBits ∘ toSpecBytes`) are the bits of each byte
in turn. -/
theorem bits_toSpecBytes (m : List UInt8) :
    (bytesToBits (toSpecBytes m)).toList = m.flatMap byteBits := by
  apply List.ext_getElem?
  intro i
  rw [getElem?_flatMap_byteBits]
  simp only [bytesToBits, toSpecBytes, Vector.toList_ofFn, List.getElem?_ofFn]
  split
  · rename_i h
    have h8 : i / 8 < m.length := by omega
    simp [List.getElem?_eq_getElem h8]
  · rename_i h
    have h8 : m.length ≤ i / 8 := by omega
    simp [List.getElem?_eq_none h8]

/-! ## The padding's bits -/

theorem byteBits_zero : byteBits 0 = List.replicate 8 false := by decide
theorem byteBits_0x01 : byteBits 0x01 = true :: List.replicate 7 false := by decide
theorem byteBits_0x80 : byteBits 0x80 = List.replicate 7 false ++ [true] := by decide
theorem byteBits_0x81 : byteBits 0x81 = true :: (List.replicate 6 false ++ [true]) := by decide

theorem flatMap_zeros (n : Nat) : (zeros n).flatMap byteBits = List.replicate (8 * n) false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zeros, List.flatMap_cons, ih, byteBits_zero, List.replicate_append_replicate]
    congr 1
    omega

/-- The bits of our padding after a last part of `r < 136` bytes: `1, 0^(8(136 - r) - 2), 1`. -/
theorem flatMap_pad (r : Nat) (h : r < 136) :
    (pad r).flatMap byteBits = true :: (List.replicate (8 * (136 - r) - 2) false ++ [true]) := by
  unfold pad
  split
  · subst_vars
    simp [byteBits_0x81]
  · rw [List.flatMap_cons, List.flatMap_append, flatMap_zeros, byteBits_0x01,
      show 8 * (136 - r) - 2 = 7 + (8 * (134 - r) + 7) by omega,
      ← List.replicate_append_replicate, ← List.replicate_append_replicate]
    simp [byteBits_0x80]

/-- B7: our message with our padding has the bits of the message followed by pad10*1(1088, 8·|m|). -/
theorem pad_spec : PadStatement := by
  intro m
  rw [bits_toSpecBytes, vappend_toList, bits_toSpecBytes, pad101_toList, padLen_j_eq,
    List.flatMap_append, flatMap_pad _ (Nat.mod_lt _ (by decide))]

end CheckerProofs.Fips202
