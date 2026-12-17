/-
bit-level facts about the specification's strings, each over a symbolic
index, used by AddBlock.lean (B6) and Absorb.lean (B9). Never a whole 1600-bit state at once: a bit
of `stateToString` is named by its lane `(x, y)` and its position `z` in the lane, and two strings are
equal when their bits are, lane by lane (`string_ext`). Core Lean only: no Mathlib.
-/
module

public import PROOF.CheckerProofs.Fips202.Statements

@[expose] public section

namespace CheckerProofs.Fips202.B

open Spec.SHA3
open Spec (𝔹 bytesToBits bitsToBytes)
open scoped Spec.Notations

/-- Bit `i` of the specification's XOR of two bit strings. -/
theorem getElem_xor_vec {n : Nat} (a c : Vector Bool n) (i : Nat) (h : i < n) :
    (a ^^^ c)[i] = (a[i] != c[i]) := by
  show (Vector.zipWith (· != ·) a c)[i] = _
  simp [Vector.getElem_zipWith]

/-- Bit `i` of `Bits.zeroExtend v m`: bit `i` of `v`, or 0 past its end. -/
theorem getElem_zeroExtend {n : Nat} (v : Vector Bool n) (m i : Nat) (h : i < m) :
    (Spec.Bits.zeroExtend v m)[i] = if h' : i < n then v[i] else false := by
  simp [Spec.Bits.zeroExtend]

/-- Bit `i` of the specification's bits of our bytes: bit `i % 8` of byte `i / 8`. -/
theorem getElem_bytesToBits_toSpecBytes (m : List UInt8) (i : Nat) (h : i < 8 * m.length) :
    (bytesToBits (toSpecBytes m))[i] = (m[i / 8]'(by omega)).toBitVec.getLsbD (i % 8) := by
  simp only [bytesToBits, toSpecBytes, Vector.getElem_ofFn]
  rfl

/-- Bit `z` of lane `(x, y)` is a bit of the 1600-bit string. -/
theorem idx_lt (x y : Fin 5) (z : Nat) (hz : z < 64) : 64 * (5 * y.val + x.val) + z < b := by
  show _ < 1600; omega

/-- Bit `64 (5 y + x) + z` of `stateToString A` is bit `z` of lane `(x, y)` (FIPS 202 §3.1.3). -/
theorem getElem_stateToString (A : State) (x y : Fin 5) (z : Nat) (hz : z < 64) :
    (stateToString A)[64 * (5 * y.val + x.val) + z]'(idx_lt x y z hz) = A[x][y][z] := by
  have e1 : (64 * (5 * y.val + x.val) + z) / 64 % 5 = x.val := by omega
  have e2 : (64 * (5 * y.val + x.val) + z) / 64 / 5 = y.val := by omega
  have e3 : (64 * (5 * y.val + x.val) + z) % 64 = z := by omega
  simp only [stateToString, Vector.getElem_ofFn, e1, e2, e3, Fin.getElem_fin]

/-- Two 1600-bit strings are equal when bit `z` of each lane `(x, y)` is. -/
theorem string_ext {V W : Vector Bool b}
    (h : ∀ (x y : Fin 5) (z : Nat) (hz : z < 64),
      V[64 * (5 * y.val + x.val) + z]'(idx_lt x y z hz) =
        W[64 * (5 * y.val + x.val) + z]'(idx_lt x y z hz)) :
    V = W := by
  apply Vector.ext
  intro i hi
  have hi' : i < 1600 := hi
  obtain ⟨x, y, z, hz, rfl⟩ : ∃ (x y : Fin 5) (z : Nat), z < 64 ∧ i = 64 * (5 * y.val + x.val) + z :=
    ⟨⟨i / 64 % 5, by omega⟩, ⟨i / 64 / 5, by omega⟩, i % 64, by omega, by simp; omega⟩
  exact h x y z hz

end CheckerProofs.Fips202.B
