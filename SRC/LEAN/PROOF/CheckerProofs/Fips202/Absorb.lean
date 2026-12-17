module

public import PROOF.CheckerProofs.Fips202.AddBlock

@[expose] public section

namespace CheckerProofs.Fips202.B

open Spec.SHA3
open Spec (𝔹 bytesToBits bitsToBytes)
open scoped Spec.Notations
open Checker.Keccak (takeLanes addBlock absorb permute roundConstants zero)

/-- The specification's block `i` of the bytes `P`, already zero-extended to the 1600 bits of the
state: bit `j < 1088` is bit `j % 8` of byte `136 i + j / 8`, the bits from 1088 on are 0. -/
def zblock (P : List UInt8) (i : Nat) : Vector Bool b :=
  Vector.ofFn fun j =>
    decide (j.val < 1088) && (P.getD (136 * i + j.val / 8) 0).toBitVec.getLsbD (j.val % 8)

/-- The specification's absorbing loop over the bits of a byte string, with any permutation `f`, is
the fold of `S ↦ f (S ⊕ Z)` over the zero-extended blocks `zblock P 0, …, zblock P (|P| / 136 - 1)`,
from the string of zeros. -/
theorem sponge_absorb_bytes (f : Vector Bool b → Vector Bool b) (P : List UInt8)
    (h : (8 * P.length) % 1088 = 0) :
    SPONGE.absorb f 1088 (bytesToBits (toSpecBytes P)) h (by decide) =
      ((List.range' 0 (P.length / 136)).map (zblock P)).foldl (fun S Z => f (S ^^^ Z)) 0 := by
  simp only [SPONGE.absorb, Vector.forIn_pure_yield_eq_foldl, bind_pure, Id.run_pure]
  rw [← Vector.foldl_toList, blocks, Vector.toList_ofFn]
  refine (List.foldl_map (f := fun a => Spec.Bits.zeroExtend a b)
    (g := fun S Z => f (S ^^^ Z))).symm.trans ?_
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range']
    apply Vector.ext
    intro j hj
    rw [getElem_zeroExtend _ _ _ hj]
    simp only [zblock, Vector.getElem_ofFn, Spec.slice]
    by_cases hj' : j < 1088
    · have hP : i * 1088 + j < 8 * P.length := by simp at h1; omega
      rw [dite_eq_left hj', getElem_bytesToBits_toSpecBytes _ _ hP]
      have e1 : 136 * (0 + 1 * i) + j / 8 = (i * 1088 + j) / 8 := by omega
      have e2 : j % 8 = (i * 1088 + j) % 8 := by omega
      rw [e1, e2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      simp [hj']
    · rw [dite_eq_right hj']
      simp [hj']

/-- Our state of all zeros is the specification's string of zeros (its literal `0`, which is
`Bits.ofNatLE 0` by the specification's scoped instance). -/
theorem stateToString_zero : stateToString (toSpec zero) = 0 := by
  have hl : ∀ x y : Fin 5, (toSpec zero)[x][y] = toLane 0 := by
    simp only [forall_fin5]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;> rfl
  apply string_ext
  intro x y z hz
  rw [getElem_stateToString _ x y z hz, hl, getElem_toLane _ _ hz]
  show _ = (Spec.Bits.ofNatLE 0 : Vector Bool b)[_]
  simp [Spec.Bits.ofNatLE]

/-- One step of our loop at block `o` of `P`: adding the 17 lanes that `takeLanes` reads from the
bytes after the first `o` blocks is the specification's `S ⊕ zblock P o`. From B6, on the block
`(P.drop (136 o)).take 136`. -/
theorem addBlock_zblock (P : List UInt8) (o : Nat) (s : Checker.Keccak.State) (ls : List UInt64)
    (r : List UInt8) (hP : 136 * (o + 1) ≤ P.length)
    (hls : takeLanes 17 (P.drop (136 * o)) = some (ls, r)) :
    stateToString (toSpec (addBlock s ls)) = stateToString (toSpec s) ^^^ zblock P o := by
  have htl : ((P.drop (136 * o)).take 136).length = 136 := by simp; omega
  obtain ⟨ls', hls', -⟩ :=
    Checker.Keccak.takeLanes_some 17 ((P.drop (136 * o)).take 136) (by omega)
  have happ := takeLanes_append 17 _ ((P.drop (136 * o)).drop 136) _ _ hls'
  rw [List.take_append_drop, hls] at happ
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj happ)
  have key : Spec.Bits.zeroExtend (bytesToBits (toSpecBytes ((P.drop (136 * o)).take 136))) b =
      zblock P o := by
    apply Vector.ext
    intro j hj
    rw [getElem_zeroExtend _ _ _ hj]
    simp only [zblock, Vector.getElem_ofFn]
    by_cases hj' : j < 1088
    · have hb : j < 8 * ((P.drop (136 * o)).take 136).length := by omega
      rw [dite_eq_left hb, getElem_bytesToBits_toSpecBytes _ _ hb]
      simp only [List.getElem_take, List.getElem_drop]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      simp [hj']
    · rw [dite_eq_right (by omega)]
      simp [hj']
  rw [addBlock_spec s _ ls _ htl hls', key]

/-- Our loop over `k` blocks, from block `o` of `P` on and from any state, is the specification's
loop over the blocks `o, …, o + k - 1`, from that state's string. From B4 and B6. -/
theorem absorb_blocks (hperm : PermuteStatement) (P : List UInt8) :
    ∀ (k o : Nat) (s : Checker.Keccak.State), 136 * (o + k) ≤ P.length →
      stateToString (toSpec (absorb k (P.drop (136 * o)) s).1) =
        ((List.range' o k).map (zblock P)).foldl (fun S Z => KECCAK_f (S ^^^ Z))
          (stateToString (toSpec s)) := by
  intro k
  induction k with
  | zero => intro o s _; simp [absorb]
  | succ k ih =>
    intro o s hk
    have hm : 8 * 17 ≤ (P.drop (136 * o)).length := by simp; omega
    obtain ⟨ls, hls, -⟩ := Checker.Keccak.takeLanes_some 17 _ hm
    simp only [absorb, hls]
    rw [List.drop_drop, show 136 * o + 8 * 17 = 136 * (o + 1) by omega, ih (o + 1) _ (by omega)]
    simp only [List.range'_succ, List.map_cons, List.foldl_cons]
    rw [hperm, addBlock_zblock P o s ls _ (by omega) hls]

end CheckerProofs.Fips202.B

namespace CheckerProofs.Fips202

open Spec.SHA3
open Spec (𝔹 bytesToBits bitsToBytes)
open scoped Spec.Notations
open Checker.Keccak (absorb zero)
open B (sponge_absorb_bytes absorb_blocks stateToString_zero)

theorem absorb_spec (hperm : PermuteStatement) : AbsorbStatement := by
  intro P h
  rw [sponge_absorb_bytes KECCAK_f P h]
  have := absorb_blocks hperm P (P.length / 136) 0 zero (by omega)
  simp only [Nat.mul_zero, List.drop_zero] at this
  rw [this, stateToString_zero]

end CheckerProofs.Fips202
