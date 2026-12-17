/-
Trial (14 Dec 2026): χ on our lanes is the specification's χ under `toSpec`, lane by lane.
Core Lean only: no Mathlib.
-/
module

public import PROOF.CheckerProofs.Fips202.Steps

@[expose] public section

namespace CheckerProofs.Fips202

open Spec.SHA3
open scoped Spec.Notations
open Checker.Keccak (rotl round roundConstants)

/-- One lane of the specification's χ, for every state and lane. -/
theorem chi_get (A : State) (x y : Fin 5) :
    (χ A)[x][y] = A[x][y] ⊕ (~~~A[x + 1][y] &&& A[x + 2][y]) := by
  simp [χ]

theorem chi_spec (s : Checker.Keccak.State) : toSpec (chiL s) = χ (toSpec s) := by
  apply state_ext
  simp only [forall_fin5, chi_get]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
  simp [toSpec, chiL, toLane_xor, toLane_and, toLane_not, fin5_val_three, fin5_val_four]

end CheckerProofs.Fips202
