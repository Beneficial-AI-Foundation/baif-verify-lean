/-
`Checker.modPow`, the function that is compiled to WebAssembly, is exponentiation in Mathlib's
integers modulo `m`. Proofs that need Mathlib live in this nested package; the executable
package builds without it.

Each requirement is a plain sentence, its source in this repository (file and line, or doc
section), then the Lean statement, proved.
-/
module

public import CODE.Checker.Arith
public import PROOF.Checker.Requirements
public import Mathlib.Data.ZMod.Basic

public section

namespace Checker.Requirements

/-- Seen in the integers modulo `m`, `modPow b e m` is the power `b ^ e`. -/
theorem modPow_cast (b e m : ℕ) : ((modPow b e m : ℕ) : ZMod m) = (b : ZMod m) ^ e := by
  rw [modPow_eq, ZMod.natCast_mod, Nat.cast_pow]

/-- For a modulus that is not zero, `modPow b e m` is the canonical representative (the one
below `m`) of that power. The hypothesis `NeZero m` is met by every modulus but 0. -/
theorem modPow_eq_val (b e m : ℕ) [NeZero m] : modPow b e m = ((b : ZMod m) ^ e).val := by
  rw [← modPow_cast, ZMod.val_natCast, modPow_eq, Nat.mod_mod]

end Checker.Requirements
