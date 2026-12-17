/-
Trial (14 Dec 2026): ι on our lanes is the specification's ι under `toSpec`, for a round constant
whose lane is the specification's `ι.RC i`, lane by lane.
Core Lean only: no Mathlib.
-/
module

public import PROOF.CheckerProofs.Fips202.Steps

@[expose] public section

namespace CheckerProofs.Fips202

open Spec.SHA3
open scoped Spec.Notations
open Checker.Keccak (rotl round roundConstants)

/-- One lane of the specification's ι, for every state, round and lane. -/
theorem iota_get (A : State) (i : Nat) (x y : Fin 5) :
    (ι A i)[x][y] = if x = 0 ∧ y = 0 then A[x][y] ⊕ ι.RC i else A[x][y] := by
  simp [ι]

theorem iota_spec (s : Checker.Keccak.State) (rc : UInt64) (i : Nat) (h : toLane rc = ι.RC i) :
    toSpec (iotaL s rc) = ι (toSpec s) i := by
  apply state_ext
  simp only [forall_fin5, iota_get]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
  simp [toSpec, iotaL, toLane_xor, h, fin5_val_three, fin5_val_four]

end CheckerProofs.Fips202
