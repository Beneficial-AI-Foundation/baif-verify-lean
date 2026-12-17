/-
Trial (14 Dec 2026): the specification's finite tables, computed by the kernel.

- `rho_offsets`: `ρ.Offsets`, which the specification computes by the loop of Algorithm 2, is this
  table of 25 numbers (before `% 64`).
- `iota_RC`: for each of our 24 round constants, its lane is the specification's `ι.RC i`, which the
  specification computes from `rc` (Algorithm 5) by Algorithm 6.
Both by `decide +kernel`, after the specification's `for … in [a : b]` loops are rewritten as loops
over `List.range'` by core's `Std.Legacy.Range.forIn_eq_forIn_range'` (and its `forIn'` form): the
range loop itself is well-founded recursion, on which the kernel's evaluation gets stuck.
-/
module

public import PROOF.CheckerProofs.Fips202.Lane

@[expose] public section

namespace CheckerProofs.Fips202

open Spec.SHA3

theorem rho_offsets : ρ.Offsets =
    #v[#v[0, 36, 3, 105, 210],
       #v[1, 300, 10, 45, 66],
       #v[190, 6, 171, 15, 253],
       #v[28, 55, 153, 21, 120],
       #v[91, 276, 231, 136, 78]] := by
  simp only [ρ.Offsets, Std.Legacy.Range.forIn_eq_forIn_range']
  decide +kernel

theorem roundConstants_length : Checker.Keccak.roundConstants.length = 24 := by
  decide +kernel

theorem iota_RC : ∀ (i : Nat) (h : i < Checker.Keccak.roundConstants.length),
    ι.RC i = toLane Checker.Keccak.roundConstants[i] := by
  simp only [ι.RC, rc, Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.forIn_eq_forIn_range']
  decide +kernel

end CheckerProofs.Fips202
