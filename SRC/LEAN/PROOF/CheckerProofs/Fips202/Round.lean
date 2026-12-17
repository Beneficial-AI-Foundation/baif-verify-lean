/-
Trial (14 Dec 2026): one round of `Checker.Keccak` is the specification's `Rnd`, for every state and
every round index of our table, through `toSpec` (CheckerProofs/Fips202/Lane.lean).

`Checker.Keccak.round` computes the five steps in one expression. Here it is split, on our own
lanes, into `thetaL`, `rhoPiL`, `chiL` and `iotaL` (`round_eq_steps`, by `rfl`: the same terms),
and each step is proved equal to the specification's step (`θ`, `π ∘ ρ`, `χ`, `ι`) under `toSpec`.
Core Lean only: no Mathlib.
-/
module

public import PROOF.CheckerProofs.Fips202.Theta
public import PROOF.CheckerProofs.Fips202.RhoPi
public import PROOF.CheckerProofs.Fips202.Chi
public import PROOF.CheckerProofs.Fips202.Iota

@[expose] public section

namespace CheckerProofs.Fips202

open Spec.SHA3
open scoped Spec.Notations
open Checker.Keccak (rotl round roundConstants)

/-- THE TRIAL'S THEOREM. One round of ours, with the round constant of index `i` of our table, is the
specification's round `Rnd` of index `i`, for every state. Our table has 24 constants
(`roundConstants_length`), the rounds `0 … 23` of KECCAK-f[1600] (`KECCAK_p 24` runs `Rnd` for
`iᵣ` from `12 + 2ℓ - 24 = 0` to `23`): the bound is the table's length, not a restriction. -/
theorem round_spec (s : Checker.Keccak.State) (i : Nat) (h : i < roundConstants.length) :
    toSpec (round s roundConstants[i]) = Rnd (toSpec s) i := by
  rw [round_eq_steps, iota_spec _ _ i (iota_RC i h).symm, chi_spec, rhoPi_spec, theta_spec]
  rfl

end CheckerProofs.Fips202
