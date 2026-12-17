/-
B5, eight bytes as a lane. Our `lane b0 … b7` (the least significant byte
first) is the specification's `bytesToBits` of the eight bytes (the least significant bit of each
byte first): bit `z` of the lane is bit `z % 8` of byte `z / 8`.

Per bit over a symbolic index: the bit of one byte shifted into the word (`getLsbD_shift_byte`), the
bit of the lane as the OR of the eight (`lane_getLsbD`), then one split on `z / 8` (eight cases, the
position `z % 8` in the byte stays symbolic). Core Lean only: no Mathlib.
-/
module

public import PROOF.CheckerProofs.Fips202.Statements

@[expose] public section

namespace CheckerProofs.Fips202.B

open Spec.SHA3
open Spec (𝔹 bytesToBits bitsToBytes)
open scoped Spec.Notations
open Checker.Keccak (lane)

/-- Bit `i` of a byte shifted left by `8 k` bits in a word: bit `i % 8` of the byte when
`i / 8 = k`, else 0. -/
theorem getLsbD_shift_byte (b : UInt8) (n : UInt64) (k i : Nat) (hn : n.toNat = 8 * k)
    (hk : k < 8) (hi : i < 64) :
    (b.toUInt64 <<< n).toBitVec.getLsbD i = (decide (i / 8 = k) && b.toBitVec.getLsbD (i % 8)) := by
  have hn' : n.toBitVec.toNat = 8 * k := hn
  simp only [UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64, BitVec.shiftLeft_eq',
    BitVec.toNat_umod, hn', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  rw [show 8 * k % (64 : BitVec 64).toNat = 8 * k by simp; omega]
  by_cases hq : i / 8 = k
  · have e : i - 8 * k = i % 8 := by omega
    simp [hq, e, hi, show ¬ i < 8 * k by omega, show i % 8 < 64 by omega]
  · by_cases hlt : i < 8 * k
    · simp [hlt, hq]
    · have : 8 ≤ i - 8 * k := by omega
      simp [hlt, hq, BitVec.getLsbD_of_ge _ _ this]

/-- Bit `i` of a byte as a word (not shifted): bit `i` of the byte when `i / 8 = 0`, else 0. -/
theorem getLsbD_byte (b : UInt8) (i : Nat) (hi : i < 64) :
    (b.toUInt64).toBitVec.getLsbD i = (decide (i / 8 = 0) && b.toBitVec.getLsbD (i % 8)) := by
  simp only [UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h : i < 8
  · simp [h, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
  · have h8 : ¬ i / 8 = 0 := by omega
    simp [h8, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h)]

/-- Bit `i` of `lane b0 … b7`: the OR, over the eight bytes, of "this byte is byte `i / 8`, and its
bit `i % 8`". -/
theorem lane_getLsbD (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (i : Nat) (hi : i < 64) :
    (lane b0 b1 b2 b3 b4 b5 b6 b7).toBitVec.getLsbD i =
      ((decide (i / 8 = 0) && b0.toBitVec.getLsbD (i % 8)) ||
       (decide (i / 8 = 1) && b1.toBitVec.getLsbD (i % 8)) ||
       (decide (i / 8 = 2) && b2.toBitVec.getLsbD (i % 8)) ||
       (decide (i / 8 = 3) && b3.toBitVec.getLsbD (i % 8)) ||
       (decide (i / 8 = 4) && b4.toBitVec.getLsbD (i % 8)) ||
       (decide (i / 8 = 5) && b5.toBitVec.getLsbD (i % 8)) ||
       (decide (i / 8 = 6) && b6.toBitVec.getLsbD (i % 8)) ||
       (decide (i / 8 = 7) && b7.toBitVec.getLsbD (i % 8))) := by
  simp only [lane, UInt64.toBitVec_or, BitVec.getLsbD_or, getLsbD_byte _ _ hi,
    getLsbD_shift_byte _ 8 1 i rfl (by decide) hi, getLsbD_shift_byte _ 16 2 i rfl (by decide) hi,
    getLsbD_shift_byte _ 24 3 i rfl (by decide) hi, getLsbD_shift_byte _ 32 4 i rfl (by decide) hi,
    getLsbD_shift_byte _ 40 5 i rfl (by decide) hi, getLsbD_shift_byte _ 48 6 i rfl (by decide) hi,
    getLsbD_shift_byte _ 56 7 i rfl (by decide) hi, Bool.or_assoc]

/-- Bit `z` of `lane b0 … b7` is bit `z % 8` of byte `z / 8` of any list that starts with the eight
bytes (`getD`, so that no bound is needed; AddBlock.lean uses it for the lanes of `takeLanes`). -/
theorem lane_getLsbD_getD (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (rest : List UInt8) (z : Nat)
    (hz : z < 64) :
    (lane b0 b1 b2 b3 b4 b5 b6 b7).toBitVec.getLsbD z =
      ((b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).getD (z / 8) 0).toBitVec.getLsbD
        (z % 8) := by
  rw [lane_getLsbD _ _ _ _ _ _ _ _ z hz]
  have key : ∀ (q r : Nat) (hq : q < 8),
      ((decide (q = 0) && b0.toBitVec.getLsbD r) || (decide (q = 1) && b1.toBitVec.getLsbD r) ||
       (decide (q = 2) && b2.toBitVec.getLsbD r) || (decide (q = 3) && b3.toBitVec.getLsbD r) ||
       (decide (q = 4) && b4.toBitVec.getLsbD r) || (decide (q = 5) && b5.toBitVec.getLsbD r) ||
       (decide (q = 6) && b6.toBitVec.getLsbD r) || (decide (q = 7) && b7.toBitVec.getLsbD r)) =
      ((b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).getD q 0).toBitVec.getLsbD r := by
    intro q r hq
    match q, hq with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
  exact key (z / 8) (z % 8) (by omega)

end CheckerProofs.Fips202.B

namespace CheckerProofs.Fips202

open Spec.SHA3
open Spec (𝔹 bytesToBits bitsToBytes)
open scoped Spec.Notations
open Checker.Keccak (lane)
open B (lane_getLsbD)

/-- B5 PROVED: our `lane` of eight bytes is the specification's bits of the eight bytes. -/
theorem laneBytes_spec : LaneBytesStatement := by
  intro b0 b1 b2 b3 b4 b5 b6 b7
  apply Vector.ext
  intro i hi
  have hi' : i < 64 := hi
  simp only [getElem_toLane _ _ hi', lane_getLsbD _ _ _ _ _ _ _ _ i hi', bytesToBits,
    Vector.getElem_ofFn, BitVec.testBit_toNat]
  have key : ∀ (q r : Nat) (hq : q < 8),
      ((decide (q = 0) && b0.toBitVec.getLsbD r) || (decide (q = 1) && b1.toBitVec.getLsbD r) ||
       (decide (q = 2) && b2.toBitVec.getLsbD r) || (decide (q = 3) && b3.toBitVec.getLsbD r) ||
       (decide (q = 4) && b4.toBitVec.getLsbD r) || (decide (q = 5) && b5.toBitVec.getLsbD r) ||
       (decide (q = 6) && b6.toBitVec.getLsbD r) || (decide (q = 7) && b7.toBitVec.getLsbD r)) =
      (#v[b0.toBitVec, b1.toBitVec, b2.toBitVec, b3.toBitVec, b4.toBitVec, b5.toBitVec,
        b6.toBitVec, b7.toBitVec] : 𝔹 8)[q].getLsbD r := by
    intro q r hq
    match q, hq with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp
  exact key (i / 8) (i % 8) (by omega)

end CheckerProofs.Fips202
