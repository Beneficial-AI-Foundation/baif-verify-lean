module

public import PROOF.CheckerProofs.Fips202.Statements

@[expose] public section

namespace CheckerProofs.Fips202

open Spec.SHA3
open scoped Spec.Notations

/-- Bit `i` of the string of a state: bit `i % 64` of lane `(i / 64 % 5, i / 64 / 5)`. -/
theorem stateToString_get (A : State) (i : Nat) (h : i < 1600) :
    (stateToString A)[i] =
      ((A[i / 64 % 5]'(Nat.mod_lt _ (by decide)))[i / 64 / 5]'(by omega))[i % 64]'(Nat.mod_lt _ (by decide)) := by
  simp only [stateToString, Vector.getElem_ofFn, w]

/-- Bit `z` of lane `(x, y)` of the state of a string: bit `64 (5y + x) + z` of the string. -/
theorem stringToState_get (S : Vector Bool b) (x y z : Nat) (hx : x < 5) (hy : y < 5) (hz : z < 64) :
    (stringToState S)[x][y][z] = S[64 * (5 * y + x) + z]'(by simp only [b]; omega) := by
  simp only [stringToState, Vector.getElem_ofFn, w]

/-- B3: the state of the string of a state is the state. -/
theorem stringToState_stateToString (A : State) : stringToState (stateToString A) = A := by
  apply Vector.ext; intro x hx
  apply Vector.ext; intro y hy
  apply Vector.ext; intro z hz
  have hz' : z < 64 := hz
  rw [stringToState_get _ _ _ _ hx hy hz', stateToString_get _ _ (by omega)]
  have e1 : (64 * (5 * y + x) + z) / 64 % 5 = x := by omega
  have e2 : (64 * (5 * y + x) + z) / 64 / 5 = y := by omega
  have e3 : (64 * (5 * y + x) + z) % 64 = z := by omega
  simp only [e1, e2, e3]

/-- B3, the fixed statement of `Statements.lean`. -/
theorem string_state : StringStateStatement := stringToState_stateToString

end CheckerProofs.Fips202
