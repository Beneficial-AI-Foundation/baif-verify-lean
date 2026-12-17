module

public import PROOF.CheckerProofs.Fips202.StringState

@[expose] public section

namespace CheckerProofs.Fips202

open Spec.SHA3
open scoped Spec.Notations
open Checker.Keccak (permute round roundConstants)

/-- A loop over a list in `Id` that ignores the membership proof and always yields is a left fold. -/
theorem forIn'_yield_eq_foldl {α β : Type} (l : List α) (f : β → α → β) (init : β) :
    forIn' (m := Id) l init (fun a _ b => pure (ForInStep.yield (f b a))) = pure (l.foldl f init) := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih => simp only [List.forIn'_cons, List.foldl_cons]; exact ih (f init a)

/-- The specification's KECCAK-f[1600] is the fold of its 24 rounds `Rnd · 0`, …, `Rnd · 23` over
the state of the string, back to a string. -/
theorem KECCAK_f_eq (S : Vector Bool b) :
    KECCAK_f S = stateToString ((List.range' 0 24).foldl Rnd (stringToState S)) := by
  simp only [KECCAK_f, KECCAK_p, Std.Legacy.Range.forIn'_eq_forIn'_range']
  rw [forIn'_yield_eq_foldl]
  rfl

/-- One step of `permute`. -/
theorem permute_cons (rc : UInt64) (rcs : List UInt64) (s : Checker.Keccak.State) :
    permute (rc :: rcs) s = permute rcs (round s rc) := rfl

/-- The last `n` of our rounds, from index `k` on, are the specification's rounds `k`, …,
`k + n - 1`, for every state. -/
theorem permute_drop_spec (n : Nat) : ∀ (k : Nat) (s : Checker.Keccak.State),
    k + n = roundConstants.length →
      toSpec (permute (roundConstants.drop k) s) = (List.range' k n).foldl Rnd (toSpec s) := by
  induction n with
  | zero =>
    intro k s h
    rw [Nat.add_zero] at h
    subst h
    rw [List.drop_length]
    rfl
  | succ n ih =>
    intro k s h
    have hk : k < roundConstants.length := by omega
    rw [List.drop_eq_getElem_cons hk, permute_cons, List.range'_succ, List.foldl_cons,
      ← round_spec s k hk]
    exact ih (k + 1) _ (by omega)

/-- Our 24 rounds are the specification's `Rnd · 0`, …, `Rnd · 23`, for every state. -/
theorem permute_spec_state (s : Checker.Keccak.State) :
    toSpec (permute roundConstants s) = (List.range' 0 24).foldl Rnd (toSpec s) := by
  rw [← permute_drop_spec 24 0 s (by rw [roundConstants_length]), List.drop_zero]

/-- B4, the fixed statement of `Statements.lean`. -/
theorem permute_spec : PermuteStatement := by
  intro s
  rw [KECCAK_f_eq, stringToState_stateToString, permute_spec_state]

end CheckerProofs.Fips202
