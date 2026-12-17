/-
The executable Jacobian arithmetic of `Checker/Curve.lean` against the group law of Mathlib's
Weierstrass curves: doubling, addition in every case, and scalar multiplication. Everything here
is for an arbitrary prime `p` and an arbitrary curve `y² = x³ + b` over `ZMod p`; nothing looks
inside a 256-bit number. The requirements MF1.1 to MF1.3 and MJ1 to MJ3
(`CheckerProofs/Requirements.lean`) name the theorems of this file.

The map from the executable representation to Mathlib's group is `toPoint`:
  `(X, Y, Z)`  ↦  `![(X : ZMod p), Y, Z]`  ↦  `WeierstrassCurve.Jacobian.Point.toAffine`
which is the affine point `(X / Z², Y / Z³)` when `Z ≠ 0` in `ZMod p` and the triple is a
nonsingular point of the curve, and the group's zero otherwise. The theorems are about triples
that satisfy the invariant `Valid`: coordinates below `p`, and a nonsingular point of the curve in
Mathlib's sense (which includes the triples with `Z = 0`, `Y² = X³`, `X ≠ 0`: the representatives
of infinity).

A proof file of the Mathlib package: never linked into the WebAssembly module.
-/
module

public import Checker.Curve
public import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Point
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace Checker.Curve

open WeierstrassCurve
open scoped WeierstrassCurve.Jacobian

/-! ## The curve `y² = x³ + b`, and the executable formulas over any commutative ring -/

/-- The Weierstrass curve `y² = x³ + b` over `F`: `a₁ = a₂ = a₃ = a₄ = 0`, `a₆ = b`. -/
def curveOf {F : Type} [CommRing F] (b : F) : WeierstrassCurve F := ⟨0, 0, 0, 0, b⟩

section formulas

variable {F : Type} [CommRing F] (b : F)

theorem curveOf_a₁ : (curveOf b).a₁ = 0 := rfl

theorem curveOf_a₂ : (curveOf b).a₂ = 0 := rfl

theorem curveOf_a₃ : (curveOf b).a₃ = 0 := rfl

theorem curveOf_a₄ : (curveOf b).a₄ = 0 := rfl

theorem curveOf_a₆ : (curveOf b).a₆ = b := rfl

omit [CommRing F] in
theorem vec3_ext {a b c a' b' c' : F} (ha : a = a') (hb : b = b') (hc : c = c') :
    (![a, b, c] : Fin 3 → F) = ![a', b', c'] := by
  subst ha hb hc
  rfl

/-- The doubling formula of `jdbl`, over `F`. -/
def dblF (X Y Z : F) : Fin 3 → F :=
  ![9 * X ^ 4 - 8 * X * Y ^ 2, 3 * X ^ 2 * (12 * X * Y ^ 2 - 9 * X ^ 4) - 8 * Y ^ 4, 2 * Y * Z]

/-- The general-case addition formula of `jadd`, over `F`. -/
def addF (X1 Y1 Z1 X2 Y2 Z2 : F) : Fin 3 → F :=
  ![(Y2 * Z1 ^ 3 - Y1 * Z2 ^ 3) ^ 2 - (X2 * Z1 ^ 2 - X1 * Z2 ^ 2) ^ 3
      - 2 * (X1 * Z2 ^ 2) * (X2 * Z1 ^ 2 - X1 * Z2 ^ 2) ^ 2,
    (Y2 * Z1 ^ 3 - Y1 * Z2 ^ 3) * (X1 * Z2 ^ 2 * (X2 * Z1 ^ 2 - X1 * Z2 ^ 2) ^ 2
        - ((Y2 * Z1 ^ 3 - Y1 * Z2 ^ 3) ^ 2 - (X2 * Z1 ^ 2 - X1 * Z2 ^ 2) ^ 3
          - 2 * (X1 * Z2 ^ 2) * (X2 * Z1 ^ 2 - X1 * Z2 ^ 2) ^ 2))
      - Y1 * Z2 ^ 3 * (X2 * Z1 ^ 2 - X1 * Z2 ^ 2) ^ 3,
    (X2 * Z1 ^ 2 - X1 * Z2 ^ 2) * Z1 * Z2]

/-- The doubling formula is Mathlib's `dblXYZ` on `y² = x³ + b`, for every triple. -/
theorem dblF_eq (X Y Z : F) : dblF X Y Z = Jacobian.dblXYZ (curveOf b) ![X, Y, Z] := by
  simp only [dblF, Jacobian.dblXYZ, Jacobian.dblX, Jacobian.dblY, Jacobian.negDblY, Jacobian.dblZ,
    Jacobian.dblU_eq, Jacobian.negY, Jacobian.fin3_def_ext, curveOf_a₁,
    curveOf_a₂, curveOf_a₃, curveOf_a₄]
  refine vec3_ext ?_ ?_ ?_ <;> ring

/-- The addition formula is Mathlib's `addXYZ` scaled by `-(Z₁ Z₂)`, for two triples that satisfy
the curve's equation. -/
theorem addF_eq {X1 Y1 Z1 X2 Y2 Z2 : F}
    (h1 : Jacobian.Equation (curveOf b) ![X1, Y1, Z1])
    (h2 : Jacobian.Equation (curveOf b) ![X2, Y2, Z2]) :
    addF X1 Y1 Z1 X2 Y2 Z2 =
      (-(Z1 * Z2)) • Jacobian.addXYZ (curveOf b) ![X1, Y1, Z1] ![X2, Y2, Z2] := by
  have hx := Jacobian.addX_eq' h1 h2
  have hy := Jacobian.negAddY_eq' (W' := curveOf b) ![X1, Y1, Z1] ![X2, Y2, Z2]
  simp only [Jacobian.addZ, Jacobian.fin3_def_ext, curveOf_a₁, curveOf_a₂] at hx hy
  rw [Jacobian.smul_fin3, addF]
  refine vec3_ext ?_ ?_ ?_
  · rw [Jacobian.addXYZ_X]
    linear_combination -hx
  · rw [Jacobian.addXYZ_Y, Jacobian.addY, Jacobian.negY_eq]
    simp only [Jacobian.addZ, Jacobian.fin3_def_ext, curveOf_a₁, curveOf_a₃]
    linear_combination -hy - (Y1 * Z2 ^ 3 - Y2 * Z1 ^ 3) * hx
  · rw [Jacobian.addXYZ_Z, Jacobian.addZ]
    simp only [Jacobian.fin3_def_ext]
    ring

end formulas

/-! ## The field operations, seen in `ZMod p` -/

section field

variable {p : ℕ}

theorem fadd_lt (hp : 0 < p) (a b : ℕ) : fadd p a b < p := Nat.mod_lt _ hp

theorem fsub_lt (hp : 0 < p) (a b : ℕ) : fsub p a b < p := Nat.mod_lt _ hp

theorem fmul_lt (hp : 0 < p) (a b : ℕ) : fmul p a b < p := Nat.mod_lt _ hp

theorem cast_fadd (a b : ℕ) : ((fadd p a b : ℕ) : ZMod p) = a + b := by
  rw [fadd, ZMod.natCast_mod, Nat.cast_add]

theorem cast_fmul (a b : ℕ) : ((fmul p a b : ℕ) : ZMod p) = a * b := by
  rw [fmul, ZMod.natCast_mod, Nat.cast_mul]

theorem cast_fsub (hp : 0 < p) (a b : ℕ) : ((fsub p a b : ℕ) : ZMod p) = a - b := by
  rw [fsub, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (Nat.mod_lt b hp).le,
    ZMod.natCast_self, ZMod.natCast_mod]
  ring

/-- Two numbers below `p` are equal as soon as they are equal in `ZMod p`. -/
theorem eq_of_cast_eq {a b : ℕ} (ha : a < p) (hb : b < p) (h : (a : ZMod p) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

/-- A number below `p` that is not zero is not zero in `ZMod p`. -/
theorem cast_ne_zero {a : ℕ} (ha : a < p) (h0 : a ≠ 0) : (a : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact h0 (Nat.eq_zero_of_dvd_of_lt h ha)

end field

/-! ## Two facts about multiples in a commutative monoid, for the double-and-add loop -/

theorem step_odd {G : Type} [AddCommMonoid G] (A B : G) (m : ℕ) :
    A + B + m • (B + B) = A + (2 * m + 1) • B := by
  rw [add_nsmul, mul_nsmul, two_nsmul, one_nsmul, add_assoc, add_comm B]

theorem step_even {G : Type} [AddCommMonoid G] (A B : G) (m : ℕ) :
    A + m • (B + B) = A + (2 * m) • B := by
  rw [mul_nsmul, two_nsmul]

/-! ## The representation and its invariant -/

section group

variable {p : ℕ} [Fact p.Prime] (b : ZMod p)

/-- An executable triple, seen in `ZMod p`. -/
def rep (p : ℕ) (P : JPoint) : Fin 3 → ZMod p := ![(P.x : ZMod p), (P.y : ZMod p), (P.z : ZMod p)]

/-- The representation invariant: coordinates below `p`, and a nonsingular point of the curve
`y² = x³ + b` in Mathlib's Jacobian coordinates. -/
structure Valid (P : JPoint) : Prop where
  x_lt : P.x < p
  y_lt : P.y < p
  z_lt : P.z < p
  nonsingular : Jacobian.Nonsingular (curveOf b) (rep p P)

/-- The point of Mathlib's group that an executable triple stands for. -/
noncomputable def toPoint (P : JPoint) : (curveOf b).toAffine.Point :=
  Jacobian.Point.toAffine (curveOf b) (rep p P)

theorem prime_pos : 0 < p := (Fact.out : p.Prime).pos

variable {b}

theorem cast_z_ne_zero {P : JPoint} (hP : Valid b P) (hz : P.z ≠ 0) : rep p P 2 ≠ 0 :=
  cast_ne_zero hP.z_lt hz

theorem toPoint_of_z_eq_zero {P : JPoint} (hz : P.z = 0) : toPoint b P = 0 :=
  Jacobian.Point.toAffine_of_Z_eq_zero (by simp [rep, hz])

/-! ## The point at infinity -/

theorem rep_jinf : rep p jinf = ![1, 1, 0] := by
  simp [rep, jinf]

theorem valid_jinf : Valid b jinf where
  x_lt := (Fact.out : p.Prime).one_lt
  y_lt := (Fact.out : p.Prime).one_lt
  z_lt := prime_pos
  nonsingular := by rw [rep_jinf]; exact Jacobian.nonsingular_zero

theorem toPoint_jinf : toPoint b jinf = 0 :=
  toPoint_of_z_eq_zero rfl

/-! ## Doubling -/

theorem rep_jdbl (P : JPoint) : rep p (jdbl p P) = Jacobian.dblXYZ (curveOf b) (rep p P) := by
  rw [rep, rep, ← dblF_eq]
  simp only [jdbl, dblF, cast_fmul, cast_fsub prime_pos, Nat.cast_ofNat]
  all_goals (refine vec3_ext ?_ ?_ ?_ <;> ring)

theorem valid_jdbl {P : JPoint} (hP : Valid b P) : Valid b (jdbl p P) where
  x_lt := fsub_lt prime_pos _ _
  y_lt := fsub_lt prime_pos _ _
  z_lt := fmul_lt prime_pos _ _
  nonsingular := by
    rw [rep_jdbl (b := b), ← Jacobian.add_self]
    exact Jacobian.nonsingular_add hP.nonsingular hP.nonsingular

/-- Executable doubling is `P + P` in Mathlib's group. -/
theorem toPoint_jdbl {P : JPoint} (hP : Valid b P) :
    toPoint b (jdbl p P) = toPoint b P + toPoint b P := by
  rw [toPoint, rep_jdbl (b := b), ← Jacobian.add_self,
    Jacobian.Point.toAffine_add hP.nonsingular hP.nonsingular]
  rfl

/-! ## Addition, in every case -/

/-- A triple that is a unit multiple, in the weighted sense of Jacobian coordinates, of Mathlib's
sum of two valid triples is valid and stands for the sum of the two points. -/
theorem spec_of_rep_eq {P Q R : JPoint} (hP : Valid b P) (hQ : Valid b Q)
    (hx : R.x < p) (hy : R.y < p) (hz : R.z < p) {u : ZMod p} (hu : IsUnit u)
    (h : rep p R = u • Jacobian.add (curveOf b) (rep p P) (rep p Q)) :
    Valid b R ∧ toPoint b R = toPoint b P + toPoint b Q := by
  refine ⟨⟨hx, hy, hz, ?_⟩, ?_⟩
  · rw [h, Jacobian.nonsingular_smul _ hu]
    exact Jacobian.nonsingular_add hP.nonsingular hQ.nonsingular
  · rw [toPoint, h, Jacobian.Point.toAffine_smul _ hu]
    exact Jacobian.Point.toAffine_add hP.nonsingular hQ.nonsingular

/-- Executable addition keeps the invariant and is `P + Q` in Mathlib's group, whichever of its
five branches runs. -/
theorem jadd_spec {P Q : JPoint} (hP : Valid b P) (hQ : Valid b Q) :
    Valid b (jadd p P Q) ∧ toPoint b (jadd p P Q) = toPoint b P + toPoint b Q := by
  unfold jadd
  by_cases hPz : P.z = 0
  · -- `P` is infinity
    rw [ite_eq_left hPz, toPoint_of_z_eq_zero hPz, zero_add]
    exact ⟨hQ, rfl⟩
  rw [ite_eq_right hPz]
  by_cases hQz : Q.z = 0
  · -- `Q` is infinity
    rw [ite_eq_left hQz, toPoint_of_z_eq_zero hQz, add_zero]
    exact ⟨hP, rfl⟩
  rw [ite_eq_right hQz]
  have hPz' : rep p P 2 ≠ 0 := cast_z_ne_zero hP hPz
  have hQz' : rep p Q 2 ≠ 0 := cast_z_ne_zero hQ hQz
  have hadd : toPoint b P + toPoint b Q =
      Jacobian.Point.toAffine (curveOf b) (Jacobian.add (curveOf b) (rep p P) (rep p Q)) :=
    (Jacobian.Point.toAffine_add hP.nonsingular hQ.nonsingular).symm
  -- the two comparisons, in `ZMod p`
  have hx_iff : fmul p P.x (fmul p Q.z Q.z) = fmul p Q.x (fmul p P.z P.z) ↔
      rep p P 0 * rep p Q 2 ^ 2 = rep p Q 0 * rep p P 2 ^ 2 := by
    constructor
    · intro h
      have h' := congrArg (Nat.cast : ℕ → ZMod p) h
      simp only [cast_fmul] at h'
      simp only [rep, Jacobian.fin3_def_ext]
      linear_combination h'
    · intro h
      apply eq_of_cast_eq (fmul_lt prime_pos _ _) (fmul_lt prime_pos _ _)
      simp only [rep, Jacobian.fin3_def_ext] at h
      simp only [cast_fmul]
      linear_combination h
  have hy_iff : fmul p P.y (fmul p Q.z (fmul p Q.z Q.z)) = fmul p Q.y (fmul p P.z (fmul p P.z P.z)) ↔
      rep p P 1 * rep p Q 2 ^ 3 = rep p Q 1 * rep p P 2 ^ 3 := by
    constructor
    · intro h
      have h' := congrArg (Nat.cast : ℕ → ZMod p) h
      simp only [cast_fmul] at h'
      simp only [rep, Jacobian.fin3_def_ext]
      linear_combination h'
    · intro h
      apply eq_of_cast_eq (fmul_lt prime_pos _ _) (fmul_lt prime_pos _ _)
      simp only [rep, Jacobian.fin3_def_ext] at h
      simp only [cast_fmul]
      linear_combination h
  by_cases hu : fmul p P.x (fmul p Q.z Q.z) = fmul p Q.x (fmul p P.z P.z)
  · have hx := hx_iff.mp hu
    simp only [ite_eq_left hu]
    by_cases hs : fmul p P.y (fmul p Q.z (fmul p Q.z Q.z)) = fmul p Q.y (fmul p P.z (fmul p P.z P.z))
    · -- the same point: double
      have hy := hy_iff.mp hs
      rw [ite_eq_left hs]
      refine ⟨valid_jdbl hP, ?_⟩
      rw [toPoint_jdbl hP]
      congr 1
      exact Jacobian.Point.toAffine_of_equiv (Jacobian.equiv_of_X_eq_of_Y_eq hPz' hQz' hx hy)
    · -- opposite points: infinity
      have hy := hy_iff.not.mp hs
      rw [ite_eq_right hs]
      refine ⟨valid_jinf, ?_⟩
      rw [toPoint_jinf, hadd,
        Jacobian.add_of_Y_ne hP.nonsingular.left hQ.nonsingular.left hPz' hQz' hx hy,
        Jacobian.Point.toAffine_smul _ (Jacobian.isUnit_addU_of_Y_ne hPz' hQz' hy),
        Jacobian.Point.toAffine_zero]
  · -- the general case
    have hx := hx_iff.not.mp hu
    simp only [ite_eq_right hu]
    have hunit : IsUnit (-((P.z : ZMod p) * (Q.z : ZMod p))) :=
      (Ne.isUnit (mul_ne_zero hPz' hQz')).neg
    refine spec_of_rep_eq hP hQ (fsub_lt prime_pos _ _) (fsub_lt prime_pos _ _)
      (fmul_lt prime_pos _ _) hunit ?_
    rw [Jacobian.add_of_not_equiv (Jacobian.not_equiv_of_X_ne hx)]
    refine Eq.trans ?_ (addF_eq b hP.nonsingular.left hQ.nonsingular.left)
    simp only [rep, addF, cast_fmul, cast_fsub prime_pos, Nat.cast_ofNat]
    all_goals (refine vec3_ext ?_ ?_ ?_ <;> ring)

/-- Executable addition is `P + Q` in Mathlib's group, in every case. -/
theorem toPoint_jadd {P Q : JPoint} (hP : Valid b P) (hQ : Valid b Q) :
    toPoint b (jadd p P Q) = toPoint b P + toPoint b Q :=
  (jadd_spec hP hQ).2

theorem valid_jadd {P Q : JPoint} (hP : Valid b P) (hQ : Valid b Q) : Valid b (jadd p P Q) :=
  (jadd_spec hP hQ).1

/-! ## Scalar multiplication -/

theorem jmulLoop_spec (fuel : ℕ) : ∀ (base : JPoint) (k : ℕ) (acc : JPoint),
    Valid b base → Valid b acc → k ≤ fuel →
    Valid b (jmulLoop p fuel base k acc) ∧
      toPoint b (jmulLoop p fuel base k acc) = toPoint b acc + k • toPoint b base := by
  induction fuel with
  | zero =>
    intro base k acc _ hacc hk
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    exact ⟨hacc, by simp [jmulLoop]⟩
  | succ fuel ih =>
    intro base k acc hbase hacc hk
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨by simpa [jmulLoop] using hacc, by simp [jmulLoop]⟩
    · simp only [jmulLoop, ite_eq_right hk0]
      have hk2 : k / 2 ≤ fuel := by omega
      by_cases hodd : k % 2 = 1
      · rw [ite_eq_left hodd]
        obtain ⟨hv, he⟩ := jadd_spec hacc hbase
        obtain ⟨hv', he'⟩ := ih (jdbl p base) (k / 2) (jadd p acc base) (valid_jdbl hbase) hv hk2
        refine ⟨hv', ?_⟩
        have hk' : 2 * (k / 2) + 1 = k := by omega
        rw [he', he, toPoint_jdbl hbase, step_odd, hk']
      · rw [ite_eq_right hodd]
        obtain ⟨hv', he'⟩ := ih (jdbl p base) (k / 2) acc (valid_jdbl hbase) hacc hk2
        refine ⟨hv', ?_⟩
        have hk' : 2 * (k / 2) = k := by omega
        rw [he', toPoint_jdbl hbase, step_even, hk']

/-- Executable scalar multiplication keeps the invariant. -/
theorem valid_jmul {P : JPoint} (hP : Valid b P) (k : ℕ) : Valid b (jmul p k P) :=
  (jmulLoop_spec k P k jinf hP valid_jinf (Nat.le_refl k)).1

/-- Executable scalar multiplication is `k • P` in Mathlib's group, for every `k`. -/
theorem toPoint_jmul {P : JPoint} (hP : Valid b P) (k : ℕ) :
    toPoint b (jmul p k P) = k • toPoint b P := by
  have h := (jmulLoop_spec k P k jinf hP valid_jinf (Nat.le_refl k)).2
  rw [toPoint_jinf, zero_add] at h
  exact h

end group

end Checker.Curve
