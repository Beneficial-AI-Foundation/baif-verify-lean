/-
Trial (14 Dec 2026): the bridge between `Checker.Keccak` (25 lanes of type `UInt64`) and the
vendored FIPS 202 specification (`CheckerProofs/Fips202/Spec.lean`, lanes of type
`Vector Bool 64`). Core Lean only: no Mathlib.

- `toLane w`: bit `z` of the specification's lane is bit `z` of `w`, the least significant first
  (FIPS 202 §3.1.2: bit `z` of lane `(x, y)` is bit `w (5y + x) + z` of the string).
- `toSpec s`: the specification's `A[x][y]` is our field `aXY`.
- The lane operations of `Checker.Keccak.round` (`^^^`, `&&&`, `~~~`, `rotl`) are the
  specification's (`⊕`, `&&&`, `~~~`, `Vector.rotateLeft`) under `toLane`, for all inputs.
-/
module

public import PROOF.CheckerProofs.Fips202.Spec
public import CODE.Checker.Keccak

@[expose] public section

namespace CheckerProofs.Fips202

open Spec.SHA3
open scoped Spec.Notations

/-- Our lane as the specification's: bit `z` is bit `z` of the word, least significant first. -/
def toLane (w : UInt64) : Lane := Vector.ofFn fun (z : Fin 64) => w.toBitVec.getLsbD z

/-- Our state as the specification's: `A[x][y]` is our field `aXY`. -/
def toSpec (s : Checker.Keccak.State) : State :=
  #v[#v[toLane s.a00, toLane s.a01, toLane s.a02, toLane s.a03, toLane s.a04],
     #v[toLane s.a10, toLane s.a11, toLane s.a12, toLane s.a13, toLane s.a14],
     #v[toLane s.a20, toLane s.a21, toLane s.a22, toLane s.a23, toLane s.a24],
     #v[toLane s.a30, toLane s.a31, toLane s.a32, toLane s.a33, toLane s.a34],
     #v[toLane s.a40, toLane s.a41, toLane s.a42, toLane s.a43, toLane s.a44]]

theorem getElem_toLane (w : UInt64) (z : Nat) (h : z < 64) :
    (toLane w)[z] = w.toBitVec.getLsbD z := by
  simp only [toLane, Vector.getElem_ofFn]

/-- `toLane` is injective: two words with the same lane are equal. -/
theorem toLane_injective {a b : UInt64} (h : toLane a = toLane b) : a = b := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun v : Lane => v[i]) h
  simpa [getElem_toLane _ _ hi] using this

theorem toLane_xor (a b : UInt64) : toLane (a ^^^ b) = toLane a ^^^ toLane b := by
  apply Vector.ext
  intro i hi
  show _ = (Vector.zipWith (· != ·) (toLane a) (toLane b))[i]
  simp [toLane, Vector.getElem_zipWith]

theorem toLane_and (a b : UInt64) : toLane (a &&& b) = toLane a &&& toLane b := by
  apply Vector.ext
  intro i hi
  show _ = (Vector.zipWith (· && ·) (toLane a) (toLane b))[i]
  simp [toLane, Vector.getElem_zipWith]

theorem toLane_not (a : UInt64) : toLane (~~~a) = ~~~toLane a := by
  apply Vector.ext
  intro i hi
  show _ = (Vector.map (!·) (toLane a))[i]
  simp [toLane]

/-- `rotl x n` is the specification's rotation by `n` (`Vector.rotateLeft`, index `z` of the result
is index `(z + 64 - n) % 64` of the input), for `0 < n < 64`, the only amounts `rotl` is meant for
(its docstring) and the only ones `round` uses. -/
theorem toLane_rotl (x n : UInt64) (h0 : 0 < n.toNat) (h1 : n.toNat < 64) :
    toLane (Checker.Keccak.rotl x n) = (toLane x).rotateLeft n.toNat := by
  apply Vector.ext
  intro i hi
  have hi' : i < 64 := hi
  have a1 : n.toNat % 64 = n.toNat := Nat.mod_eq_of_lt h1
  have a2 : (18446744073709551616 - n.toNat) % 64 = 64 - n.toNat := by omega
  simp [Vector.rotateLeft, toLane, Checker.Keccak.rotl, a1, a2]
  by_cases hik : i < n.toNat
  · have e1 : (i + 64 - n.toNat) % 64 = 64 - n.toNat + i := by omega
    simp [hik, e1]
    exact BitVec.getLsbD_eq_getElem (by omega)
  · have e1 : (i + 64 - n.toNat) % 64 = i - n.toNat := by omega
    have e2 : 64 ≤ 64 - n.toNat + i := by omega
    simp [hik, e1, BitVec.getLsbD_of_ge _ _ e2]

/-- The specification's rotation by 0 is the identity (lane `(0, 0)`, whose offset is 0). -/
theorem rotateLeft_zero (v : Lane) : v.rotateLeft 0 = v := by
  apply Vector.ext
  intro i hi
  simp [Vector.rotateLeft, Nat.mod_eq_of_lt hi]

/-- The specification's XOR on bit vectors is associative. Needed because the specification's
notation `⊕` (`notation:65 a " ⊕ " b`, arguments at precedence 0) reads `A0 ⊕ A1 ⊕ A2` as
`A0 ⊕ (A1 ⊕ A2)`, while our `^^^` reads it as `(A0 ^^^ A1) ^^^ A2`. -/
theorem xor_assoc_vec {n : Nat} (a b c : Vector Bool n) : a ^^^ b ^^^ c = a ^^^ (b ^^^ c) := by
  apply Vector.ext
  intro i hi
  show (Vector.zipWith (· != ·) (Vector.zipWith (· != ·) a b) c)[i]
    = (Vector.zipWith (· != ·) a (Vector.zipWith (· != ·) b c))[i]
  simp [Vector.getElem_zipWith]

/-- The values of the literals 3 and 4 of `Fin 5` (core's `simp` has lemmas for 0, 1 and 2 only). -/
theorem fin5_val_three : ((3 : Fin 5) : Nat) = 3 := rfl
theorem fin5_val_four : ((4 : Fin 5) : Nat) = 4 := rfl

/-- A vector of five, from its function: the five values. -/
theorem ofFn_five {α : Type} (f : Fin 5 → α) : Vector.ofFn f = #v[f 0, f 1, f 2, f 3, f 4] := by
  apply Vector.ext
  intro i hi
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl

/-- Two states are equal when their 25 lanes are. -/
theorem state_ext {A B : State} (h : ∀ x y : Fin 5, A[x][y] = B[x][y]) : A = B := by
  apply Vector.ext
  intro x hx
  apply Vector.ext
  intro y hy
  exact h ⟨x, hx⟩ ⟨y, hy⟩

/-- A statement about every element of `Fin 5` is five statements. -/
theorem forall_fin5 {P : Fin 5 → Prop} : (∀ x, P x) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4⟩
  · intro ⟨h0, h1, h2, h3, h4⟩ x
    match x with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
    | ⟨3, _⟩ => exact h3
    | ⟨4, _⟩ => exact h4

end CheckerProofs.Fips202
