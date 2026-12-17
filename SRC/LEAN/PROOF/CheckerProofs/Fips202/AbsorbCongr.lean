/-
B11 (`AbsorbCongrStatement`, Statements.lean). Two bit strings with the same
list of bits have the same length, so they are the same vector, and `SPONGE.absorb` gives the same
state on them (the divisibility proofs are proofs of one proposition). It joins B7, stated on lists,
to B9. Core Lean only: no Mathlib.
-/
module

public import PROOF.CheckerProofs.Fips202.Statements

@[expose] public section

namespace CheckerProofs.Fips202

open Spec.SHA3

/-- B11: `SPONGE.absorb` with KECCAK-f[1600] and rate 1088 depends only on the list of bits. -/
theorem absorbCongr_spec : AbsorbCongrStatement := by
  intro n n' P P' h h' hl
  have hn : n = n' := by simpa using congrArg List.length hl
  subst hn
  obtain rfl : P = P' := Vector.toList_inj.mp hl
  rfl

end CheckerProofs.Fips202
