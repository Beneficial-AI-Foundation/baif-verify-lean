/-
the main statement (`MainStatement`, Statements.lean) from the bridge lemmas.

`main_of_bridges` proves `MainStatement` from exactly the five bridge statements it uses, taken as
hypotheses: B7 (`PadStatement`), B8 (`TwoStageStatement`), B9 (`AbsorbStatement`), B10
(`SqueezeStatement`) and B11 (`AbsorbCongrStatement`), with the definitions of `specKeccak256`,
`KECCAK` and `SPONGE`. B3-B6 are not needed here (they are inputs of B9 and B10). The chain, for a
message `m` with `P = m ++ pad (m.length % 136)` and `s` our state after absorbing `P`:

  keccak256 m
  = our four lanes of `s`, as bytes                                     (B8)
  = bitsToBytes (squeeze (stateToString (toSpec s)))                    (B10)
  = bitsToBytes (squeeze (SPONGE.absorb (bits of P)))                   (B9)
  = bitsToBytes (squeeze (SPONGE.absorb (bits of m ‖ pad10*1)))         (B11 with B7)
  = specKeccak256 m                                                     (definitions)

`main_of_absorb_squeeze` is the same with B7, B8 and B11 replaced by their proofs (Pad.lean,
TwoStage.lean, AbsorbCongr.lean): only B9 and B10 remain as hypotheses.
Core Lean only: no Mathlib.
-/
module

public import PROOF.CheckerProofs.Fips202.Pad
public import PROOF.CheckerProofs.Fips202.TwoStage
public import PROOF.CheckerProofs.Fips202.AbsorbCongr

@[expose] public section

namespace CheckerProofs.Fips202

open Spec.SHA3
open Spec (𝔹 bytesToBits bitsToBytes)
open scoped Spec.Notations
open Checker.Keccak (absorb pad zero keccak256 laneBytes pad_length)

/-- The specification's Keccak-256 with `KECCAK` and `SPONGE` unfolded: rate `1600 - 512 = 1088`,
the message's bits followed by pad10*1, absorbed, then squeezed to 256 bits. By the definitions. -/
theorem specKeccak256_eq (m : List UInt8) : specKeccak256 m =
    bitsToBytes (SPONGE.squeeze (m := 0) (d := 256) KECCAK_f 1088 #v[]
      (SPONGE.absorb KECCAK_f 1088 (bytesToBits (toSpecBytes m) ‖ «pad10*1» 1088 (8 * m.length))
        (padLen_dvd 1088 _ (by decide)) (by decide)) (by decide)) := rfl

/-- Our padded message is a whole number of blocks: its bit length is a multiple of 1088. -/
theorem padded_bits_mod (m : List UInt8) : (8 * (m ++ pad (m.length % 136)).length) % 1088 = 0 := by
  rw [List.length_append, pad_length _ (Nat.mod_lt _ (by decide))]
  omega

/-- THE MAIN STATEMENT from the five bridge statements it uses (B7, B8, B9, B10, B11). -/
theorem main_of_bridges (h7 : PadStatement) (h8 : TwoStageStatement) (h9 : AbsorbStatement)
    (h10 : SqueezeStatement) (h11 : AbsorbCongrStatement) : MainStatement := by
  intro m
  rw [h8 m]
  dsimp only
  rw [h10, h9 _ (padded_bits_mod m),
    h11 _ _ (padded_bits_mod m) (padLen_dvd 1088 _ (by decide)) (h7 m), specKeccak256_eq]

/-- THE MAIN STATEMENT from B9 and B10 alone: B7, B8 and B11 are proved (`pad_spec`,
`twoStage_spec`, `absorbCongr_spec`). -/
theorem main_of_absorb_squeeze (h9 : AbsorbStatement) (h10 : SqueezeStatement) : MainStatement :=
  main_of_bridges pad_spec twoStage_spec h9 h10 absorbCongr_spec

end CheckerProofs.Fips202
