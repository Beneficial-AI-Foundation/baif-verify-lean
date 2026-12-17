/-
B8 (`TwoStageStatement`, Statements.lean). `keccak256` absorbs in two calls:
first the whole blocks of the message `m`, then the rest with its padding (one block). That is one
call of `absorb` on the padded message `P = m ++ pad (m.length % 136)` with fuel `P.length / 136`.

- `takeLanes_append`: reading lanes from `m ++ t` when `m` has the bytes reads them from `m`.
- `absorb_append`: the first `k` steps of `absorb` on `m ++ t` read only `m`, when `m` has `k`
  whole blocks; then the remaining `j` steps go on with what is left of `m`, then `t`.
- `twoStage_spec`: `absorb_append` with `k = m.length / 136`, `j = 1`, `t` the padding, and KC2's
  lemmas (`absorb_rest_length`, `pad_length`, Checker/KeccakLemmas.lean).
Core Lean only: no Mathlib.
-/
module

public import PROOF.CheckerProofs.Fips202.Statements
public import PROOF.Checker.KeccakLemmas

@[expose] public section

namespace CheckerProofs.Fips202

open Checker.Keccak

/-- Reading `n` lanes from `m ++ t`, when they come from `m`, gives the same lanes and the rest of
`m` followed by `t`. -/
theorem takeLanes_append : ∀ (n : Nat) (m t : List UInt8) (ls : List UInt64) (r : List UInt8),
    takeLanes n m = some (ls, r) → takeLanes n (m ++ t) = some (ls, r ++ t) := by
  intro n
  induction n with
  | zero =>
    intro m t ls r h
    simp only [takeLanes, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | succ n ih =>
    intro m t ls r h
    obtain ⟨-, hlen, -⟩ := takeLanes_eq_some h
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, rfl⟩ := eight_of_length (m := m) (by omega)
    simp only [takeLanes] at h
    split at h
    · rename_i ls' r' h'
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.cons_append, takeLanes, ih rest t ls' r' h']
    · simp at h

/-- With `k` whole blocks in `m`, `absorb` on `m ++ t` runs its first `k` steps on `m` alone. -/
theorem absorb_append : ∀ (k j : Nat) (m t : List UInt8) (s : State), k ≤ m.length / 136 →
    absorb (k + j) (m ++ t) s = absorb j ((absorb k m s).2 ++ t) (absorb k m s).1 := by
  intro k
  induction k with
  | zero => intro j m t s _; simp [absorb]
  | succ k ih =>
    intro j m t s hk
    obtain ⟨ls, hls, _⟩ := takeLanes_some 17 m (by omega)
    have hls' := takeLanes_append 17 m t ls _ hls
    have hk' : k ≤ (m.drop (8 * 17)).length / 136 := by simp only [List.length_drop]; omega
    rw [show k + 1 + j = (k + j) + 1 by omega]
    simp only [absorb, hls, hls']
    exact ih j _ t _ hk'

/-- `keccak256` with its two destructuring `let`s written as projections. By the definition. -/
theorem keccak256_eq_proj (m : List UInt8) : keccak256 m =
    (let A := absorb (m.length / 136) m zero
     let B := absorb 1 (A.2 ++ pad A.2.length) A.1
     laneBytes B.1.a00 ++ laneBytes B.1.a10 ++ laneBytes B.1.a20 ++ laneBytes B.1.a30) := rfl

/-- B8: our two calls of `absorb` are one call on the padded message. -/
theorem twoStage_spec : TwoStageStatement := by
  intro m
  have hk : (m ++ pad (m.length % 136)).length / 136 = m.length / 136 + 1 := by
    rw [List.length_append, pad_length _ (Nat.mod_lt _ (by decide))]
    omega
  rw [keccak256_eq_proj]
  dsimp only
  rw [hk, absorb_append _ 1 m _ zero (Nat.le_refl _), absorb_rest_length]

end CheckerProofs.Fips202
