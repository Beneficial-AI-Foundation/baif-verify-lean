/-
Trial (14 Dec 2026): ρ then π on our lanes is the specification's `π ∘ ρ` under `toSpec`, lane by lane.
Core Lean only: no Mathlib.
-/
module

public import PROOF.CheckerProofs.Fips202.Steps
public import PROOF.CheckerProofs.Fips202.Tables

@[expose] public section

namespace CheckerProofs.Fips202

open Spec.SHA3
open scoped Spec.Notations
open Checker.Keccak (rotl round roundConstants)

/-- One lane of the specification's `π ∘ ρ`, for every state and lane. -/
theorem rhoPi_get (A : State) (x y : Fin 5) :
    (π (ρ A))[x][y] = A[x + 3 * y][x].rotateLeft (ρ.Offsets[x + 3 * y][x] % w) := by
  simp [π, ρ]

theorem rhoPi_spec (s : Checker.Keccak.State) : toSpec (rhoPiL s) = π (ρ (toSpec s)) := by
  apply state_ext
  simp only [forall_fin5, rhoPi_get, rho_offsets]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
  simp [toSpec, rhoPiL, toLane_rotl, rotateLeft_zero, w, fin5_val_three, fin5_val_four]

end CheckerProofs.Fips202
