/-
B6, one block. Adding the 17 lanes that `takeLanes 17` reads from a block of
136 bytes to our state is the specification's `S ⊕ (Pᵢ ‖ 0^c)` (Algorithm 8 step 6, written
`Bits.zeroExtend Pᵢ b`), on the state as a string.

Lane by lane, never per bit of the whole 1600: `string_ext` names a bit of the string by its lane
`(x, y)` and position `z`, both symbolic; `addBlock_lane` gives lane `(x, y)` of the new state
(25 lanes by `forall_fin5`: lanes `x + 5 y < 17` get the block's lane, the 8 others are unchanged);
`takeLanes_getLsbD` gives bit `z` of the block's lane `k` as bit `z % 8` of byte `8 k + z / 8`.
B3 (`StringStateStatement`) is not needed: the theorem is unconditional. Core Lean only: no Mathlib.
-/
module

public import PROOF.CheckerProofs.Fips202.HelpersB
public import PROOF.CheckerProofs.Fips202.LaneBytes
public import PROOF.Checker.KeccakLemmas

@[expose] public section

namespace CheckerProofs.Fips202.B

open Spec.SHA3
open Spec (𝔹 bytesToBits bitsToBytes)
open scoped Spec.Notations
open Checker.Keccak (lane takeLanes addBlock)

/-- The lanes that `takeLanes` reads: bit `z` of lane `k` is bit `z % 8` of byte `8 k + z / 8` of
the input. -/
theorem takeLanes_getLsbD : ∀ (n : Nat) (m : List UInt8) (ls : List UInt64) (r : List UInt8),
    takeLanes n m = some (ls, r) → ∀ (k : Nat) (hk : k < ls.length) (z : Nat), z < 64 →
      ls[k].toBitVec.getLsbD z = (m.getD (8 * k + z / 8) 0).toBitVec.getLsbD (z % 8) := by
  intro n
  induction n with
  | zero =>
    intro m ls r h k hk
    simp only [takeLanes, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp at hk
  | succ n ih =>
    intro m ls r h k hk z hz
    obtain ⟨-, hlen, -⟩ := Checker.Keccak.takeLanes_eq_some h
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, rfl⟩ :=
      Checker.Keccak.eight_of_length (m := m) (by omega)
    simp only [takeLanes] at h
    cases h' : takeLanes n rest with
    | none => simp [h'] at h
    | some p =>
      obtain ⟨ls', r'⟩ := p
      simp only [h', Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases k with
      | zero =>
        simpa using lane_getLsbD_getD b0 b1 b2 b3 b4 b5 b6 b7 rest z hz
      | succ k =>
        have e : 8 * (k + 1) + z / 8 = (8 * k + z / 8) + 8 := by omega
        simp only [List.getElem_cons_succ, e, List.getD_cons_succ]
        exact ih rest ls' _ h' k (by simpa using hk) z hz

/-- `takeLanes` reads only the bytes it takes: bytes appended after them change only what is
left. -/
theorem takeLanes_append : ∀ (n : Nat) (a c : List UInt8) (ls : List UInt64) (r : List UInt8),
    takeLanes n a = some (ls, r) → takeLanes n (a ++ c) = some (ls, r ++ c) := by
  intro n
  induction n with
  | zero =>
    intro a c ls r h
    simp only [takeLanes, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro a c ls r h
    obtain ⟨-, hlen, -⟩ := Checker.Keccak.takeLanes_eq_some h
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, rfl⟩ :=
      Checker.Keccak.eight_of_length (m := a) (by omega)
    simp only [takeLanes] at h
    cases h' : takeLanes n rest with
    | none => simp [h'] at h
    | some p =>
      obtain ⟨ls', r'⟩ := p
      simp only [h', Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [takeLanes, ih rest c ls' r' h']

/-- Lane `(x, y)` of `addBlock` with 17 lanes: the lanes `x + 5 y < 17` (the rate) get lane
`x + 5 y` of the block, the other 8 (the capacity) are unchanged. -/
theorem addBlock_lane (s : Checker.Keccak.State) (ls : List UInt64) (hl : ls.length = 17)
    (x y : Fin 5) :
    (toSpec (addBlock s ls))[x][y] =
      if h : 5 * y.val + x.val < 17 then
        (toSpec s)[x][y] ^^^ toLane (ls[5 * y.val + x.val]'(by omega))
      else (toSpec s)[x][y] := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, rfl⟩ :=
    Checker.Keccak.eq_of_length_eq_seventeen hl
  revert x y
  simp only [forall_fin5]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
  simp [toSpec, addBlock, toLane_xor, fin5_val_three, fin5_val_four]

end CheckerProofs.Fips202.B

namespace CheckerProofs.Fips202

open Spec.SHA3
open Spec (𝔹 bytesToBits bitsToBytes)
open scoped Spec.Notations
open B (getElem_xor_vec getElem_zeroExtend getElem_bytesToBits_toSpecBytes idx_lt
  getElem_stateToString string_ext takeLanes_getLsbD addBlock_lane)

/-- B6 PROVED: one block of 136 bytes, read as 17 lanes by `takeLanes` and added to our state, is
the specification's `S ⊕ (Pᵢ ‖ 0^c)` on the state as a string. No hypothesis besides the
statement's own. -/
theorem addBlock_spec : AddBlockStatement := by
  intro s blk ls rest hlen htake
  obtain ⟨hl17, -, -⟩ := Checker.Keccak.takeLanes_eq_some htake
  apply string_ext
  intro x y z hz
  rw [getElem_xor_vec _ _ _ (idx_lt x y z hz), getElem_stateToString _ x y z hz,
    getElem_stateToString _ x y z hz, addBlock_lane s ls hl17,
    getElem_zeroExtend _ _ _ (idx_lt x y z hz)]
  by_cases hk : 5 * y.val + x.val < 17
  · have hb : 64 * (5 * y.val + x.val) + z < 8 * blk.length := by rw [hlen]; omega
    rw [dite_eq_left hk, getElem_xor_vec _ _ _ hz, dite_eq_left hb,
      getElem_bytesToBits_toSpecBytes _ _ hb, getElem_toLane _ _ hz,
      takeLanes_getLsbD 17 blk ls rest htake _ (by omega) z hz]
    have e1 : 8 * (5 * y.val + x.val) + z / 8 = (64 * (5 * y.val + x.val) + z) / 8 := by omega
    have e2 : z % 8 = (64 * (5 * y.val + x.val) + z) % 8 := by omega
    rw [e1, e2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  · have hb : ¬ 64 * (5 * y.val + x.val) + z < 8 * blk.length := by rw [hlen]; omega
    rw [dite_eq_right hk, dite_eq_right hb, Bool.bne_false]

end CheckerProofs.Fips202
