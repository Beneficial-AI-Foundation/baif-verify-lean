/-
Public-key recovery on secp256k1, with no hypothesis beyond the function's own arguments.

`recover r s v z` is the function of `Checker/Secp256k1.lean` that runs: no scalar multiplication
by `n` at run time. With the order of the group known (`CheckerProofs/Secp256k1Order.lean`:
every point is killed by `n`), it is proved here to be

  * sound (`recover_sound`): its answer `Q` is a point of the curve with
    `r • Q = s • R - z • G`, where `R` is the point with `x = r` and `y` of parity `v`;
  * the usual verification holds (`recover_verifies`): `(z s⁻¹) • G + (r s⁻¹) • Q = R`;
  * complete (`recover_complete`): it answers whenever the numbers are in range, `R` exists and
    `s • R ≠ z • G`;
  * unique (`recover_unique`): any point of the curve that satisfies the equation is its answer;
  * all of it at once (`recover_eq_some_iff`).

`G`, `affPoint`, `•`, `+`, `-` are in Mathlib's group of the curve `y² = x³ + 7` over `ZMod p`;
`affPoint_eq_some` (in `Secp256k1Curve.lean`) says that `affPoint x y` is Mathlib's point
`some x y _` for every pair that passes `onCurve`. Only a point `R` whose `x` is exactly `r` is
spoken of: a signature whose `R` has `x = r + n` is outside these theorems, as `recover` never
tries it. The requirements MR1 to MR5 (`CheckerProofs/Requirements.lean`) name theorems of this
file.

A proof file of the Mathlib package: never linked into the WebAssembly module.
-/
module

public import PROOF.CheckerProofs.Secp256k1Order

public section

namespace Checker.Secp256k1

open Checker.Curve WeierstrassCurve

/-! ## The algebra of recovery, in any commutative group -/

/-- If `n` kills `G'` and `R'`, then `r` times the combination that `recover` computes is
`s • R' - z • G'`. -/
theorem recover_identity {A : Type} [AddCommGroup A] {G' R' : A}
    (hG : n • G' = 0) (hR : n • R' = 0) {r : ℕ} (hr0 : 0 < r) (hrn : r < n) (s z : ℕ) :
    r • (fmul n (fsub n 0 z) (finv n r) • G' + fmul n s (finv n r) • R') = s • R' - z • G' := by
  have hn : 0 < n := prime_pos
  have hr' : (r : ZMod n) ≠ 0 := cast_ne_zero hrn (Nat.pos_iff_ne_zero.mp hr0)
  have hinv := mul_inv_cancel₀ hr'
  have e1 : (r * fmul n (fsub n 0 z) (finv n r) + z) • G' = 0 := by
    apply nsmul_eq_zero_of_dvd' hG
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add, Nat.cast_mul, cast_fmul, cast_fsub hn, cast_finv hr', Nat.cast_zero]
    linear_combination (0 - (z : ZMod n)) * hinv
  have e2 : (r * fmul n s (finv n r)) • R' = s • R' := by
    apply nsmul_congr_mod hR
    rw [← ZMod.natCast_eq_natCast_iff']
    simp only [Nat.cast_mul, cast_fmul, cast_finv hr']
    linear_combination (s : ZMod n) * hinv
  rw [add_nsmul] at e1
  rw [nsmul_add, ← mul_nsmul', ← mul_nsmul', e2, eq_neg_of_add_eq_zero_left e1, sub_eq_add_neg,
    add_comm]

/-- The same with the inverse: the combination that `recover` computes is `finv n r` times
`s • R' - z • G'`. -/
theorem recover_identity_inv {A : Type} [AddCommGroup A] {G' R' : A}
    (hG : n • G' = 0) (hR : n • R' = 0) (r s z : ℕ) :
    fmul n (fsub n 0 z) (finv n r) • G' + fmul n s (finv n r) • R' =
      finv n r • (s • R' - z • G') := by
  have e1 : (fmul n (fsub n 0 z) (finv n r) + finv n r * z) • G' = 0 := by
    apply nsmul_eq_zero_of_dvd' hG
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_add, Nat.cast_mul, cast_fmul, cast_fsub n_pos, Nat.cast_zero]
    ring
  have e2 : fmul n s (finv n r) • R' = (finv n r * s) • R' := by
    apply nsmul_congr_mod hR
    rw [fmul, Nat.mod_mod, Nat.mul_comm]
  rw [add_nsmul] at e1
  rw [nsmul_sub, ← mul_nsmul', ← mul_nsmul', eq_neg_of_add_eq_zero_left e1, e2, sub_eq_add_neg,
    add_comm]

/-- The algebra of verification: if `n` kills the three elements and `r • Q' = s • R' - z • G'`,
then `(z s⁻¹) • G' + (r s⁻¹) • Q' = R'`, with the scalars reduced modulo `n` as a verifier
computes them. -/
theorem verify_identity {A : Type} [AddCommGroup A] {G' Q' R' : A}
    (hG : n • G' = 0) (hQ : n • Q' = 0) (hR : n • R' = 0) {s : ℕ} (hs0 : 0 < s) (hsn : s < n)
    {r z : ℕ} (h : r • Q' = s • R' - z • G') :
    fmul n z (finv n s) • G' + fmul n r (finv n s) • Q' = R' := by
  have e1 : fmul n z (finv n s) • G' = finv n s • (z • G') := by
    rw [← mul_nsmul]
    apply nsmul_congr_mod hG
    rw [fmul, Nat.mod_mod]
  have e2 : fmul n r (finv n s) • Q' = finv n s • (r • Q') := by
    rw [← mul_nsmul]
    apply nsmul_congr_mod hQ
    rw [fmul, Nat.mod_mod]
  have e3 : z • G' + r • Q' = s • R' := by
    rw [h]
    exact add_sub_cancel _ _
  rw [e1, e2, ← nsmul_add, e3]
  exact finv_nsmul_nsmul hR hs0 hsn

/-! ## What the code computes -/

/-- The triple `u1 • G + u2 • R` that the code builds, for any two scalars and any pair that
passes the curve check: it is valid, and it stands for that combination in Mathlib's group. -/
theorem comb_spec {x y : ℕ} (hon : onCurve x y = true) (u1 u2 : ℕ) :
    Valid ((b : ℕ) : ZMod p) (jadd p (jmul p u1 g) (jmul p u2 (jofAffine x y))) ∧
      toPoint ((b : ℕ) : ZMod p) (jadd p (jmul p u1 g) (jmul p u2 (jofAffine x y))) =
        u1 • G + u2 • affPoint x y := by
  have hR : Valid ((b : ℕ) : ZMod p) (jofAffine x y) := valid_of_onCurve hon
  refine ⟨valid_jadd (valid_jmul valid_g _) (valid_jmul hR _), ?_⟩
  rw [toPoint_jadd (valid_jmul valid_g _) (valid_jmul hR _), toPoint_jmul valid_g,
    toPoint_jmul hR]
  rfl

/-- What `recover` returns, before any algebra and without the order of the group: the numbers
were in range, there is a point `R` with `x = r` and `y` of parity `v`, and the answer is the
point `u1 • G + u2 • R` with the two scalars the code computes. -/
theorem recover_raw {r s v z qx qy : ℕ} (h : recover r s v z = some (qx, qy)) :
    ∃ ry : ℕ, ry % 2 = v ∧ onCurve r ry = true ∧
      (0 < r ∧ r < n ∧ 0 < s ∧ s < n ∧ v < 2) ∧
      onCurve qx qy = true ∧
      affPoint qx qy =
        fmul n (fsub n 0 z) (finv n r) • G + fmul n s (finv n r) • affPoint r ry := by
  simp only [recover] at h
  split at h
  next hrange =>
    split at h
    next => exact absurd h (by simp)
    next x y hlift =>
      obtain ⟨rfl, hpar, hon⟩ := liftX_sound hlift
      obtain ⟨hQv, hQe⟩ := toAffine_eq_some (comb_spec hon _ _).1 h
      exact ⟨y, hpar, hon, hrange, onCurve_of_valid hQv, hQe.trans (comb_spec hon _ _).2⟩
  next => exact absurd h (by simp)

/-! ## Soundness -/

/-- The answer of `recover`, written as in the textbooks: `Q = r⁻¹ • (s • R - z • G)`, where
`r⁻¹` is the number `finv n r = r ^ (n - 2) % n`. -/
theorem recover_inv {r s v z qx qy : ℕ} (h : recover r s v z = some (qx, qy)) :
    ∃ ry : ℕ, ry % 2 = v ∧ onCurve r ry = true ∧ onCurve qx qy = true ∧
      affPoint qx qy = finv n r • (s • affPoint r ry - z • G) := by
  obtain ⟨ry, hpar, hon, _, hQ, he⟩ := recover_raw h
  exact ⟨ry, hpar, hon, hQ, he.trans (recover_identity_inv n_smul_G (n_nsmul _) r s z)⟩

/-- SOUNDNESS of public-key recovery. If `recover r s v z` answers `(qx, qy)`, then there is a
number `ry` of parity `v` such that `R = (r, ry)` is a point of the curve, `Q = (qx, qy)` is a
point of the curve, and `r • Q = s • R - z • G` in Mathlib's group of the curve: the equation
that makes `(r, s)` a valid ECDSA signature of the hash `z` under the public key `Q`. -/
theorem recover_sound {r s v z qx qy : ℕ} (h : recover r s v z = some (qx, qy)) :
    ∃ ry : ℕ, ry % 2 = v ∧ onCurve r ry = true ∧ onCurve qx qy = true ∧
      r • affPoint qx qy = s • affPoint r ry - z • G := by
  obtain ⟨ry, hpar, hon, ⟨hr0, hrn, _, _, _⟩, hQ, he⟩ := recover_raw h
  refine ⟨ry, hpar, hon, hQ, ?_⟩
  rw [he]
  exact recover_identity n_smul_G (n_nsmul _) hr0 hrn s z

/-- The same statement with nothing but Mathlib's own notions on the side of the group: the
three points are written `Affine.Point.some x y _`, with the numbers read in `ZMod p`. -/
theorem recover_sound_some {r s v z qx qy : ℕ} (h : recover r s v z = some (qx, qy)) :
    ∃ (ry : ℕ)
      (hR : (curveOf ((b : ℕ) : ZMod p)).toAffine.Nonsingular (r : ZMod p) (ry : ZMod p))
      (hQ : (curveOf ((b : ℕ) : ZMod p)).toAffine.Nonsingular (qx : ZMod p) (qy : ZMod p))
      (hG : (curveOf ((b : ℕ) : ZMod p)).toAffine.Nonsingular (gx : ZMod p) (gy : ZMod p)),
      ry % 2 = v ∧ ry < p ∧ qx < p ∧ qy < p ∧
      r • Affine.Point.some (qx : ZMod p) (qy : ZMod p) hQ =
        s • Affine.Point.some (r : ZMod p) (ry : ZMod p) hR -
          z • Affine.Point.some (gx : ZMod p) (gy : ZMod p) hG := by
  obtain ⟨ry, hpar, hon, hQ, he⟩ := recover_sound h
  obtain ⟨hR', eR⟩ := affPoint_eq_some hon
  obtain ⟨hQ', eQ⟩ := affPoint_eq_some hQ
  obtain ⟨hG', eG⟩ := affPoint_eq_some onCurve_g
  refine ⟨ry, hR', hQ', hG', hpar, (lt_of_onCurve hon).2, (lt_of_onCurve hQ).1,
    (lt_of_onCurve hQ).2, ?_⟩
  rw [← eQ, ← eR, ← eG]
  exact he

/-- The usual verification form. If `recover r s v z` answers `Q`, then with
`u1 = z * s⁻¹` and `u2 = r * s⁻¹` modulo `n`, the point `u1 • G + u2 • Q` is `R`, the point of
the curve with `x = r` (and `y` of parity `v`). -/
theorem recover_verifies {r s v z qx qy : ℕ} (h : recover r s v z = some (qx, qy)) :
    ∃ ry : ℕ, ry % 2 = v ∧ onCurve r ry = true ∧ onCurve qx qy = true ∧
      fmul n z (finv n s) • G + fmul n r (finv n s) • affPoint qx qy = affPoint r ry := by
  obtain ⟨ry, hpar, hon, hQ, he⟩ := recover_sound h
  obtain ⟨_, _, _, ⟨_, _, hs0, hsn, _⟩, _, _⟩ := recover_raw h
  exact ⟨ry, hpar, hon, hQ, verify_identity n_smul_G (n_nsmul _) (n_nsmul _) hs0 hsn he⟩

/-- The verification form about the executable arithmetic itself, with no group in the
conclusion: computing `u1 • G + u2 • Q` with the package's own `jmul`, `jadd` and `toAffine`
gives the pair `(r, ry)`: a point whose `x` is exactly `r`. -/
theorem recover_verifies_exec {r s v z qx qy : ℕ} (h : recover r s v z = some (qx, qy)) :
    ∃ ry : ℕ, ry % 2 = v ∧ onCurve r ry = true ∧
      Curve.toAffine p (jadd p (jmul p (fmul n z (finv n s)) g)
        (jmul p (fmul n r (finv n s)) (jofAffine qx qy))) = some (r, ry) := by
  obtain ⟨ry, hpar, hon, hQ, he⟩ := recover_verifies h
  refine ⟨ry, hpar, hon, ?_⟩
  obtain ⟨hv, hT⟩ := comb_spec hQ (fmul n z (finv n s)) (fmul n r (finv n s))
  rw [he] at hT
  have hnone : Curve.toAffine p (jadd p (jmul p (fmul n z (finv n s)) g)
      (jmul p (fmul n r (finv n s)) (jofAffine qx qy))) ≠ none := by
    intro h0
    have h1 := (toAffine_eq_none_iff hv).mp h0
    rw [hT] at h1
    exact affPoint_ne_zero hon h1
  obtain ⟨⟨x, y⟩, hxy⟩ := Option.ne_none_iff_exists'.mp hnone
  obtain ⟨hxyv, hxye⟩ := toAffine_eq_some hv hxy
  rw [hT] at hxye
  obtain ⟨rfl, rfl⟩ := jofAffine_injective hxyv (valid_of_onCurve hon) hxye
  exact hxy

/-! ## Completeness -/

/-- COMPLETENESS of public-key recovery. `recover` answers whenever it should: `r` and `s` in
range, a point `R = (r, ry)` of the curve with `ry` of parity `v`, and `s • R ≠ z • G` (otherwise
the key would be the point at infinity). No hypothesis about the order of `R`. -/
theorem recover_complete {r s v z ry : ℕ} (hr0 : 0 < r) (hrn : r < n) (hs0 : 0 < s)
    (hsn : s < n) (hon : onCurve r ry = true) (hpar : ry % 2 = v)
    (hne : s • affPoint r ry ≠ z • G) :
    ∃ qx qy : ℕ, recover r s v z = some (qx, qy) := by
  have hrange : 0 < r ∧ r < n ∧ 0 < s ∧ s < n ∧ v < 2 := ⟨hr0, hrn, hs0, hsn, by omega⟩
  have hlift : liftX r v = some (r, ry) := by
    rw [← hpar]
    exact liftX_complete hon
  obtain ⟨hv, hT⟩ := comb_spec hon (fmul n (fsub n 0 z) (finv n r)) (fmul n s (finv n r))
  have hnone : Curve.toAffine p (jadd p (jmul p (fmul n (fsub n 0 z) (finv n r)) g)
      (jmul p (fmul n s (finv n r)) (jofAffine r ry))) ≠ none := by
    intro h0
    have h1 := (toAffine_eq_none_iff hv).mp h0
    rw [hT, recover_identity_inv n_smul_G (n_nsmul _) r s z] at h1
    have h3 := nsmul_finv_nsmul (n_nsmul (s • affPoint r ry - z • G)) hr0 hrn
    rw [h1, nsmul_zero] at h3
    exact hne (sub_eq_zero.mp h3.symm)
  obtain ⟨⟨qx, qy⟩, hq⟩ := Option.ne_none_iff_exists'.mp hnone
  refine ⟨qx, qy, ?_⟩
  simp only [recover, hrange, and_self, ↓reduceIte, hlift]
  exact hq

/-! ## Uniqueness, and the whole specification -/

/-- UNIQUENESS. Any pair `(qx, qy)` on the curve that satisfies the signature equation for the
point `R = (r, ry)`, with `ry` of parity `v` and the numbers in range, is what `recover`
returns. -/
theorem recover_unique {r s v z ry qx qy : ℕ} (hr0 : 0 < r) (hrn : r < n) (hs0 : 0 < s)
    (hsn : s < n) (hon : onCurve r ry = true) (hpar : ry % 2 = v) (hQ : onCurve qx qy = true)
    (heq : r • affPoint qx qy = s • affPoint r ry - z • G) :
    recover r s v z = some (qx, qy) := by
  have hne : s • affPoint r ry ≠ z • G := by
    intro h
    rw [h, sub_self] at heq
    exact affPoint_ne_zero hQ (eq_zero_of_nsmul_eq_zero (n_nsmul _) hr0 hrn heq)
  obtain ⟨qx', qy', h'⟩ := recover_complete hr0 hrn hs0 hsn hon hpar hne
  obtain ⟨ry', hpar', hon', hQ', heq'⟩ := recover_sound h'
  obtain rfl : ry' = ry := y_unique hon' hon (hpar'.trans hpar.symm)
  have hPQ : affPoint qx' qy' = affPoint qx qy :=
    calc affPoint qx' qy' = finv n r • (r • affPoint qx' qy') :=
          (finv_nsmul_nsmul (n_nsmul _) hr0 hrn).symm
      _ = finv n r • (r • affPoint qx qy) := by rw [heq', heq]
      _ = affPoint qx qy := finv_nsmul_nsmul (n_nsmul _) hr0 hrn
  obtain ⟨rfl, rfl⟩ := affPoint_injective hQ' hQ hPQ
  exact h'

/-- THE WHOLE SPECIFICATION of `recover`, in one statement: it answers `(qx, qy)` exactly when
`r` and `s` are in range, `(qx, qy)` is a point of the curve, and `r • Q = s • R - z • G` for a
point `R = (r, ry)` of the curve with `ry` of parity `v`. -/
theorem recover_eq_some_iff {r s v z qx qy : ℕ} :
    recover r s v z = some (qx, qy) ↔
      0 < r ∧ r < n ∧ 0 < s ∧ s < n ∧ onCurve qx qy = true ∧
        ∃ ry : ℕ, ry % 2 = v ∧ onCurve r ry = true ∧
          r • affPoint qx qy = s • affPoint r ry - z • G := by
  constructor
  · intro h
    obtain ⟨ry, hpar, hon, hQ, heq⟩ := recover_sound h
    obtain ⟨_, _, _, ⟨hr0, hrn, hs0, hsn, _⟩, _, _⟩ := recover_raw h
    exact ⟨hr0, hrn, hs0, hsn, hQ, ry, hpar, hon, heq⟩
  · rintro ⟨hr0, hrn, hs0, hsn, hQ, ry, hpar, hon, heq⟩
    exact recover_unique hr0 hrn hs0 hsn hon hpar hQ heq

/-- When `recover` answers at all: exactly when `r` and `s` are in range, there is a point
`R = (r, ry)` of the curve with `ry` of parity `v`, and `s • R ≠ z • G`. -/
theorem recover_isSome_iff {r s v z : ℕ} :
    (∃ qx qy : ℕ, recover r s v z = some (qx, qy)) ↔
      0 < r ∧ r < n ∧ 0 < s ∧ s < n ∧
        ∃ ry : ℕ, ry % 2 = v ∧ onCurve r ry = true ∧ s • affPoint r ry ≠ z • G := by
  constructor
  · rintro ⟨qx, qy, h⟩
    obtain ⟨ry, hpar, hon, hQ, heq⟩ := recover_sound h
    obtain ⟨_, _, _, ⟨hr0, hrn, hs0, hsn, _⟩, _, _⟩ := recover_raw h
    refine ⟨hr0, hrn, hs0, hsn, ry, hpar, hon, ?_⟩
    intro hz
    rw [hz, sub_self] at heq
    exact affPoint_ne_zero hQ (eq_zero_of_nsmul_eq_zero (n_nsmul _) hr0 hrn heq)
  · rintro ⟨hr0, hrn, hs0, hsn, ry, hpar, hon, hne⟩
    exact recover_complete hr0 hrn hs0 hsn hon hpar hne

/-! ## From verification back to recovery -/

/-- The algebra the other way, on the curve: from the verification equation
`(z s⁻¹) • G + (r s⁻¹) • Q = R` back to the signature equation `r • Q = s • R - z • G`. -/
theorem equation_of_verifies {r s z : ℕ} {Q R : Pt} (hs0 : 0 < s) (hsn : s < n)
    (h : fmul n z (finv n s) • G + fmul n r (finv n s) • Q = R) : r • Q = s • R - z • G := by
  have e1 : fmul n z (finv n s) • G = finv n s • (z • G) := by
    rw [← mul_nsmul]
    exact nsmul_congr (by rw [fmul, Nat.mod_mod]) G
  have e2 : fmul n r (finv n s) • Q = finv n s • (r • Q) := by
    rw [← mul_nsmul]
    exact nsmul_congr (by rw [fmul, Nat.mod_mod]) Q
  rw [e1, e2, ← nsmul_add] at h
  have e3 := nsmul_finv_nsmul (n_nsmul (z • G + r • Q)) hs0 hsn
  rw [h] at e3
  rw [e3]
  exact (add_sub_cancel_left _ _).symm

/-- If the signature `(r, s)` on `z` verifies under a key `Q = (qx, qy)` of the curve, the
verifier's point being `R = (r, ry)`, then `recover`, given the parity of `ry`, returns `Q`:
recovery finds the key of every signature that verifies with a point `R` whose `x` is `r`. -/
theorem recover_of_verifies {r s z ry qx qy : ℕ} (hr0 : 0 < r) (hrn : r < n) (hs0 : 0 < s)
    (hsn : s < n) (hon : onCurve r ry = true) (hQ : onCurve qx qy = true)
    (h : fmul n z (finv n s) • G + fmul n r (finv n s) • affPoint qx qy = affPoint r ry) :
    recover r s (ry % 2) z = some (qx, qy) :=
  recover_unique hr0 hrn hs0 hsn hon rfl hQ (equation_of_verifies hs0 hsn h)

end Checker.Secp256k1
