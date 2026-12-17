/-
The main theorem and the bridge lemmas, as statements. Written in the trial (14 Dec 2026) before
any was proved; every one is now proved, each in its own file: `MainStatement` by
`keccak256_eq_spec` (Bridge.lean), B3 `string_state` (StringState.lean), B4 `permute_spec`
(Permute.lean), B5 `laneBytes_spec` (LaneBytes.lean), B6 `addBlock_spec` (AddBlock.lean), B7
`pad_spec` (Pad.lean), B8 `twoStage_spec` (TwoStage.lean), B9 `absorb_spec` (Absorb.lean, from B4),
B10 `squeeze_spec` (Squeeze.lean) and B11 `absorbCongr_spec` (AbsorbCongr.lean). Requirement MK1
(CheckerProofs/Requirements.lean) states `MainStatement` again in the specification's own words,
without the names of this file.

Each statement is a `def … : Prop`, so that Lean type-checks it (every name, every length, every
conversion) apart from its proof. What the trial proved first is in Lane.lean, Tables.lean,
Steps.lean, Theta.lean, RhoPi.lean, Chi.lean, Iota.lean and Round.lean (`round_spec`); it is
named here only in comments.

The conversions, both bijective:
- our byte (`UInt8`) and the specification's (`Spec.Byte` = `BitVec 8`): `UInt8.toBitVec` and
  `UInt8.ofBitVec`, inverse to each other;
- our state and the specification's: `toSpec` (Lane.lean), with `toLane` injective
  (`toLane_injective`).
Core Lean only: no Mathlib.
-/
module

public import PROOF.CheckerProofs.Fips202.Round

@[expose] public section

namespace CheckerProofs.Fips202

open Spec.SHA3
open Spec (𝔹 bytesToBits bitsToBytes)
open scoped Spec.Notations
open Checker.Keccak (permute roundConstants absorb addBlock takeLanes lane laneBytes pad zero
  keccak256)

/-- Our byte list as the specification's byte vector: byte `i` is `m[i]`, bit for bit. -/
def toSpecBytes (m : List UInt8) : 𝔹 m.length := Vector.ofFn fun i => m[i].toBitVec

/-- Ethereum's Keccak-256 by the specification: KECCAK[c = 512] (FIPS 202 §5.2: the sponge of
KECCAK-p[1600, 24] with pad10*1 and rate 1600 - 512 = 1088) of the message's bits (§B.1, the bits
of each byte least significant first: `bytesToBits`), 256 bits out, with NO suffix (SHA3-256 would
append the two bits 01 first, §6.1); the 256 bits as 32 bytes (`bitsToBytes`). -/
def specKeccak256 (m : List UInt8) : 𝔹 32 :=
  bitsToBytes (KECCAK 512 (bytesToBits (toSpecBytes m)) 256)

/-- THE MAIN THEOREM (stated): for every message, our `keccak256` is the specification's
Keccak-256, byte for byte. No hypothesis. -/
def MainStatement : Prop :=
  ∀ m : List UInt8, keccak256 m = (specKeccak256 m).toList.map UInt8.ofBitVec

/-! ## Bridge lemmas

Proved in the trial (not restated):
- B1 lanes: `toLane_xor`, `toLane_and`, `toLane_not`, `toLane_rotl` (0 < n < 64),
  `rotateLeft_zero`, `toLane_injective` (Lane.lean);
- B2 one round: `round_spec` (Round.lean): for every state `s` and every index `i` of our table
  (24 constants), `toSpec (round s roundConstants[i]) = Rnd (toSpec s) i`. -/

/-- B3 the state as a string and back (FIPS 202 §3.1.2, §3.1.3): the specification's two
conversions are inverse, this way round. -/
def StringStateStatement : Prop :=
  ∀ A : State, stringToState (stateToString A) = A

/-- B4 the permutation: our 24 rounds are KECCAK-f[1600] = KECCAK-p[1600, 24] (§3.3, §3.4). From B2,
B3, and the loop of `KECCAK_p` (`for iᵣ in [0 : 24]`) against `permute`'s recursion on the list. -/
def PermuteStatement : Prop :=
  ∀ s : Checker.Keccak.State,
    stateToString (toSpec (permute roundConstants s)) = KECCAK_f (stateToString (toSpec s))

/-- B5 eight bytes as a lane: our `lane` (least significant byte first) is the specification's bits
of the eight bytes (`bytesToBits`, least significant bit first). -/
def LaneBytesStatement : Prop :=
  ∀ b0 b1 b2 b3 b4 b5 b6 b7 : UInt8,
    toLane (lane b0 b1 b2 b3 b4 b5 b6 b7) =
      bytesToBits (#v[b0.toBitVec, b1.toBitVec, b2.toBitVec, b3.toBitVec, b4.toBitVec,
        b5.toBitVec, b6.toBitVec, b7.toBitVec] : 𝔹 8)

/-- B6 one block: adding the 17 lanes of a block of 136 bytes to our state is the specification's
`S ⊕ (Pᵢ ‖ 0^c)` (Algorithm 8 step 6; `Bits.zeroExtend Pᵢ b`), on the state as a string. -/
def AddBlockStatement : Prop :=
  ∀ (s : Checker.Keccak.State) (blk : List UInt8) (ls : List UInt64) (rest : List UInt8),
    blk.length = 136 → takeLanes 17 blk = some (ls, rest) →
      stateToString (toSpec (addBlock s ls)) =
        stateToString (toSpec s) ^^^ Spec.Bits.zeroExtend (bytesToBits (toSpecBytes blk)) b

/-- B7 the padding: our message with our padding (`pad`: 0x01, zeros, 0x80, or the one byte 0x81)
has the bits of the message followed by pad10*1(1088, 8·|m|) (Algorithm 9: 1, 0^j, 1). As lists,
since the two lengths are equal only by arithmetic. -/
def PadStatement : Prop :=
  ∀ m : List UInt8,
    (bytesToBits (toSpecBytes (m ++ pad (m.length % 136)))).toList =
      (bytesToBits (toSpecBytes m) ‖ «pad10*1» 1088 (8 * m.length)).toList

/-- B8 our two calls of `absorb` (the whole blocks of `m`, then the last part with its padding) are
one `absorb` of the padded message. From KC2 (`absorb_succ`, Checker/KeccakLemmas.lean). -/
def TwoStageStatement : Prop :=
  ∀ m : List UInt8,
    keccak256 m =
      (let P := m ++ pad (m.length % 136)
       let s := (absorb (P.length / 136) P zero).1
       laneBytes s.a00 ++ laneBytes s.a10 ++ laneBytes s.a20 ++ laneBytes s.a30)

/-- B9 the absorbing loop: `absorb` over every block of a byte string whose length is a multiple of
136, from the zero state, is the specification's `SPONGE.absorb` (Algorithm 8 steps 4-6) with
KECCAK-f[1600] and rate 1088, on its bits. From B4 and B6 (`absorb_spec`, Absorb.lean; B5,
proved in LaneBytes.lean, is not used: B6 rests on lane lemmas of its own). -/
def AbsorbStatement : Prop :=
  ∀ (P : List UInt8) (h : (8 * P.length) % 1088 = 0),
    stateToString (toSpec (absorb (P.length / 136) P zero).1) =
      SPONGE.absorb KECCAK_f 1088 (bytesToBits (toSpecBytes P)) h (by decide)

/-- B10 the output: our first four lanes, eight bytes each, are the specification's squeeze of 256
bits at rate 1088 (Algorithm 8 steps 7-10: one block, `Trunc 256`), as 32 bytes. -/
def SqueezeStatement : Prop :=
  ∀ s : Checker.Keccak.State,
    laneBytes s.a00 ++ laneBytes s.a10 ++ laneBytes s.a20 ++ laneBytes s.a30 =
      (bitsToBytes (SPONGE.squeeze (m := 0) (d := 256) KECCAK_f 1088 #v[]
        (stateToString (toSpec s)) (by decide)) : 𝔹 32).toList.map UInt8.ofBitVec

/-- B11 a transport: `SPONGE.absorb` gives the same state on two bit strings with the same bits
(their lengths are then equal). Joins B7 (stated on lists) to B9. -/
def AbsorbCongrStatement : Prop :=
  ∀ {n n' : Nat} (P : Vector Bool n) (P' : Vector Bool n') (h : n % 1088 = 0) (h' : n' % 1088 = 0),
    P.toList = P'.toList →
      SPONGE.absorb KECCAK_f 1088 P h (by decide) = SPONGE.absorb KECCAK_f 1088 P' h' (by decide)

end CheckerProofs.Fips202
