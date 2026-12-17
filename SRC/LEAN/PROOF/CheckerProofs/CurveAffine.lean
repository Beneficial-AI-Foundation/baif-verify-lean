/-
What sits between the Jacobian arithmetic (`CheckerProofs/CurveJacobian.lean`) and a particular
curve, for an arbitrary prime `p` and an arbitrary curve `y² = x³ + b` over `ZMod p`:

  * multiples in a group whose elements are killed by a number, and by a prime;
  * the inverse by `modPow` (Fermat's little theorem);
  * affine pairs, and the conversion from Jacobian to affine coordinates.

Nothing here looks inside a 256-bit number, and nothing here knows the order of any group: the
lemmas about multiples take "this element is killed by `n`" as a hypothesis about that element.
The requirements MF1.4, MA1.1 and MA1.2 (`CheckerProofs/Requirements.lean`) name theorems of this
file.

A proof file of the Mathlib package: never linked into the WebAssembly module.
-/
module

public import PROOF.CheckerProofs.CurveJacobian
public import PROOF.CheckerProofs.ModPow
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace Checker.Curve

open WeierstrassCurve
open scoped WeierstrassCurve.Jacobian

/-! ## Multiples of an element that `n` kills -/

theorem nsmul_eq_zero_of_dvd' {A : Type} [AddMonoid A] {P : A} {n m : ℕ} (h : n • P = 0)
    (hd : n ∣ m) : m • P = 0 := by
  obtain ⟨t, rfl⟩ := hd
  rw [mul_nsmul, h, nsmul_zero]

theorem nsmul_mod' {A : Type} [AddMonoid A] {P : A} {n : ℕ} (h : n • P = 0) (a : ℕ) :
    a • P = (a % n) • P := by
  conv_lhs => rw [← Nat.mod_add_div a n, add_nsmul, mul_nsmul, h, nsmul_zero, add_zero]

theorem nsmul_congr_mod {A : Type} [AddMonoid A] {P : A} {n a c : ℕ} (h : n • P = 0)
    (hac : a % n = c % n) : a • P = c • P := by
  rw [nsmul_mod' h a, nsmul_mod' h c, hac]

/-! ## The affine equation of `y² = x³ + b` -/

/-- The affine equation of `curveOf b`, in Mathlib's sense, is `y² = x³ + b`. -/
theorem equation_curveOf {F : Type} [CommRing F] (b x y : F) :
    (curveOf b).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + b := by
  rw [Affine.equation_iff]
  simp only [curveOf_a₁, curveOf_a₂, curveOf_a₃, curveOf_a₄, curveOf_a₆]
  constructor <;> intro h <;> linear_combination h

section generic

variable {p : ℕ} [Fact p.Prime] {b : ZMod p}

/-! ## The inverse -/

/-- `finv p a` is the inverse of `a` in `ZMod p` (Fermat's little theorem). -/
theorem cast_finv {a : ℕ} (ha : (a : ZMod p) ≠ 0) :
    ((finv p a : ℕ) : ZMod p) = (a : ZMod p)⁻¹ := by
  rw [finv, Requirements.modPow_cast]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ]
  have h2 : p - 2 + 1 = p - 1 := by
    have := (Fact.out : p.Prime).two_le
    omega
  rw [h2]
  exact ZMod.pow_card_sub_one_eq_one ha

/-- The same in numbers: for `0 < a < p`, `a * finv p a` leaves the remainder of `1`. -/
theorem mul_finv_mod {a : ℕ} (h0 : 0 < a) (hlt : a < p) : a * finv p a % p = 1 % p := by
  have ha : (a : ZMod p) ≠ 0 := cast_ne_zero hlt (Nat.pos_iff_ne_zero.mp h0)
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, cast_finv ha, mul_inv_cancel₀ ha,
    Nat.cast_one]

/-! ## Multiples of an element that a prime kills -/

/-- Multiplying by `finv p r` undoes multiplying by `r`, on an element that the prime `p`
kills. -/
theorem finv_nsmul_nsmul {A : Type} [AddMonoid A] {P : A} (hP : p • P = 0) {r : ℕ}
    (hr0 : 0 < r) (hrp : r < p) : finv p r • (r • P) = P := by
  rw [← mul_nsmul, nsmul_congr_mod hP (mul_finv_mod hr0 hrp), one_nsmul]

/-- And the other way round. -/
theorem nsmul_finv_nsmul {A : Type} [AddMonoid A] {P : A} (hP : p • P = 0) {r : ℕ}
    (hr0 : 0 < r) (hrp : r < p) : r • (finv p r • P) = P := by
  rw [← mul_nsmul', nsmul_congr_mod hP (mul_finv_mod hr0 hrp), one_nsmul]

/-- An element that the prime `p` kills, and that some `r` with `0 < r < p` kills, is zero. -/
theorem eq_zero_of_nsmul_eq_zero {A : Type} [AddMonoid A] {P : A} (hP : p • P = 0) {r : ℕ}
    (hr0 : 0 < r) (hrp : r < p) (h : r • P = 0) : P = 0 := by
  have e := finv_nsmul_nsmul hP hr0 hrp
  rw [h, nsmul_zero] at e
  exact e.symm

/-! ## Affine pairs -/

theorem rep_jofAffine (x y : ℕ) : rep p (jofAffine x y) = ![(x : ZMod p), (y : ZMod p), 1] := by
  simp [rep, jofAffine]

/-- A pair below `p` that satisfies `y² = x³ + b` is a valid triple, when `2`, `3` and `b` are
not zero in `ZMod p` (then every point of the curve is nonsingular). -/
theorem valid_jofAffine (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0) (hb : b ≠ 0) {x y : ℕ}
    (hx : x < p) (hy : y < p) (h : (y : ZMod p) ^ 2 = (x : ZMod p) ^ 3 + b) :
    Valid b (jofAffine x y) where
  x_lt := hx
  y_lt := hy
  z_lt := (Fact.out : p.Prime).one_lt
  nonsingular := by
    rw [rep_jofAffine, Jacobian.nonsingular_some, Affine.nonsingular_iff, Affine.equation_iff]
    simp only [curveOf_a₁, curveOf_a₂, curveOf_a₃, curveOf_a₄, curveOf_a₆]
    refine ⟨by linear_combination h, ?_⟩
    by_contra hcon
    rw [not_or, not_ne_iff, not_ne_iff] at hcon
    obtain ⟨h1, h2'⟩ := hcon
    have hy0 : (y : ZMod p) = 0 := by
      have : (2 : ZMod p) * y = 0 := by linear_combination h2'
      exact (mul_eq_zero.mp this).resolve_left h2
    have hx0 : (x : ZMod p) = 0 := by
      have : (3 : ZMod p) * (x : ZMod p) ^ 2 = 0 := by linear_combination -h1
      exact (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp this).resolve_left h3)
    apply hb
    rw [hy0, hx0] at h
    linear_combination -h

/-- What a valid affine pair means: Mathlib's point `some x y _`. -/
theorem toPoint_jofAffine {x y : ℕ} (hv : Valid b (jofAffine x y)) :
    ∃ h : (curveOf b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
      toPoint b (jofAffine x y) = Affine.Point.some (x : ZMod p) (y : ZMod p) h := by
  have hns : Jacobian.Nonsingular (curveOf b) ![(x : ZMod p), (y : ZMod p), 1] := by
    rw [← rep_jofAffine]
    exact hv.nonsingular
  refine ⟨(Jacobian.nonsingular_some ..).mp hns, ?_⟩
  rw [toPoint, rep_jofAffine]
  exact Jacobian.Point.toAffine_some hns

/-- A valid affine pair has coordinates below `p` that satisfy the equation. -/
theorem equation_of_valid {x y : ℕ} (hv : Valid b (jofAffine x y)) :
    x < p ∧ y < p ∧ (y : ZMod p) ^ 2 = (x : ZMod p) ^ 3 + b := by
  obtain ⟨h, -⟩ := toPoint_jofAffine hv
  exact ⟨hv.x_lt, hv.y_lt, (equation_curveOf b _ _).mp h.1⟩

/-- A valid affine pair is not the group's zero. -/
theorem toPoint_jofAffine_ne_zero {x y : ℕ} (hv : Valid b (jofAffine x y)) :
    toPoint b (jofAffine x y) ≠ 0 := by
  obtain ⟨h, e⟩ := toPoint_jofAffine hv
  rw [e]
  exact Affine.Point.some_ne_zero _

/-- Two valid affine pairs that stand for the same point are the same pair of numbers. -/
theorem jofAffine_injective {x y x' y' : ℕ} (hv : Valid b (jofAffine x y))
    (hv' : Valid b (jofAffine x' y'))
    (h : toPoint b (jofAffine x y) = toPoint b (jofAffine x' y')) : x = x' ∧ y = y' := by
  obtain ⟨h1, e1⟩ := toPoint_jofAffine hv
  obtain ⟨h2, e2⟩ := toPoint_jofAffine hv'
  rw [e1, e2] at h
  injection h with hx hy
  exact ⟨eq_of_cast_eq hv.x_lt hv'.x_lt hx, eq_of_cast_eq hv.y_lt hv'.y_lt hy⟩

/-! ## The conversion to affine coordinates -/

/-- A triple that is a unit multiple, in the weighted sense, of a valid triple is valid and
stands for the same point. -/
theorem spec_of_rep_smul {P R : JPoint} (hP : Valid b P) (hx : R.x < p) (hy : R.y < p)
    (hz : R.z < p) {u : ZMod p} (hu : IsUnit u) (h : rep p R = u • rep p P) :
    Valid b R ∧ toPoint b R = toPoint b P := by
  refine ⟨⟨hx, hy, hz, ?_⟩, ?_⟩
  · rw [h, Jacobian.nonsingular_smul _ hu]
    exact hP.nonsingular
  · rw [toPoint, h, Jacobian.Point.toAffine_smul _ hu]
    rfl

/-- The pair that `toAffine` returns is a valid affine pair and stands for the same point. -/
theorem toAffine_eq_some {P : JPoint} (hP : Valid b P) {x y : ℕ}
    (h : toAffine p P = some (x, y)) :
    Valid b (jofAffine x y) ∧ toPoint b (jofAffine x y) = toPoint b P := by
  by_cases hz : P.z = 0
  · simp [toAffine, hz] at h
  · have hz' : (P.z : ZMod p) ≠ 0 := cast_ne_zero hP.z_lt hz
    simp only [toAffine, hz, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine spec_of_rep_smul hP (fmul_lt prime_pos _ _) (fmul_lt prime_pos _ _)
      (Fact.out : p.Prime).one_lt (u := (P.z : ZMod p)⁻¹) (Ne.isUnit (inv_ne_zero hz')) ?_
    rw [Jacobian.smul_fin3]
    simp only [rep, jofAffine, cast_fmul, cast_finv hz', Jacobian.fin3_def_ext, Nat.cast_one]
    refine vec3_ext (by ring) (by ring) (inv_mul_cancel₀ hz').symm

/-- `toAffine` returns nothing exactly for the triples that stand for the group's zero. -/
theorem toAffine_eq_none_iff {P : JPoint} (hP : Valid b P) :
    toAffine p P = none ↔ toPoint b P = 0 := by
  by_cases hz : P.z = 0
  · simp [toAffine, hz, toPoint_of_z_eq_zero (b := b) hz]
  · have hz' : rep p P 2 ≠ 0 := cast_z_ne_zero hP hz
    have hne : toPoint b P ≠ 0 := by
      rw [toPoint, Jacobian.Point.toAffine_of_Z_ne_zero hP.nonsingular hz']
      exact Affine.Point.some_ne_zero _
    simp [toAffine, hz, hne]

/-- A valid triple that stands for the group's zero has `Z = 0`. -/
theorem z_eq_zero_of_toPoint_eq_zero {P : JPoint} (hP : Valid b P) (h : toPoint b P = 0) :
    P.z = 0 := by
  by_contra hz
  have hnone := (toAffine_eq_none_iff hP).mpr h
  simp [toAffine, hz] at hnone

end generic

end Checker.Curve
