/-
Trial (14 Dec 2026): θ on our lanes is the specification's θ under `toSpec`, proved lane by lane:
one lemma for a lane of the specification's θ (`theta_get`), then 25 small goals. (A first version
proved it with one `simp` over the whole state: 26 s to compile, and its kernel replay in
leanchecker did not end within 600 s. This one: see the trial's account.)
Core Lean only: no Mathlib.
-/
module

public import PROOF.CheckerProofs.Fips202.Steps

@[expose] public section

namespace CheckerProofs.Fips202

open Spec.SHA3
open scoped Spec.Notations
open Checker.Keccak (rotl round roundConstants)

/-- One lane of the specification's θ, for every state and lane. -/
theorem theta_get (A : State) (x y : Fin 5) :
    (θ A)[x][y] = A[x][y] ⊕ ((A[x - 1][0] ⊕ (A[x - 1][1] ⊕ (A[x - 1][2] ⊕ (A[x - 1][3] ⊕ A[x - 1][4])))) ⊕
      (A[x + 1][0] ⊕ (A[x + 1][1] ⊕ (A[x + 1][2] ⊕ (A[x + 1][3] ⊕ A[x + 1][4])))).rotateLeft 1) := by
  simp [θ]

theorem theta_spec (s : Checker.Keccak.State) : toSpec (thetaL s) = θ (toSpec s) := by
  apply state_ext
  simp only [forall_fin5, theta_get]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
  simp [toSpec, thetaL, toLane_xor, toLane_rotl, xor_assoc_vec, fin5_val_three, fin5_val_four]

end CheckerProofs.Fips202
