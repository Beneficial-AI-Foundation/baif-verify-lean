/-
secp256k1 as a curve in Mathlib, with no hypothesis left open:

  * the two primes, proved in `CheckerProofs/Secp256k1Primes.lean`, as global instances, so that
    no theorem below carries `[Fact (Nat.Prime p)]` or `[Fact (Nat.Prime n)]`;
  * the points `Pt`, the meaning `affPoint` of a pair of numbers, the generator `G`;
  * `n • G = 0` and `G ≠ 0`;
  * the lift of an `x` (`liftX`): sound and complete.

For the order of the group (`CheckerProofs/Secp256k1Order.lean`, which imports this file):
`n • G = 0` is obtained here from `toPoint_jmul` (scalar multiplication is Mathlib's `•` for
every scalar, proved by induction in `CurveJacobian.lean` for any prime `p`) and one kernel
evaluation. Nothing in this file or in the files it imports says anything about the number of
points of the curve.

The requirements MP1, MP2, MC1, MC2.1 to MC2.3, MC3.1, MC3.2, ML1.1 and ML1.2
(`CheckerProofs/Requirements.lean`) name theorems of this file.

A proof file of the Mathlib package: never linked into the WebAssembly module.
-/
module

public import CODE.Checker.Secp256k1
public import PROOF.CheckerProofs.CurveAffine
public import PROOF.CheckerProofs.Secp256k1Primes

@[expose] public section

namespace Checker.Secp256k1

open Checker.Curve WeierstrassCurve

/-! ## The two primes -/

/-- The field's modulus is prime (a Pratt certificate, checked by the kernel). -/
theorem p_prime : Nat.Prime p := Checker.Primes.prime_p

/-- The order of the generator is prime (a Pratt certificate, checked by the kernel). -/
theorem n_prime : Nat.Prime n := Checker.Primes.prime_n

instance fact_p_prime : Fact (Nat.Prime p) := ⟨p_prime⟩

instance fact_n_prime : Fact (Nat.Prime n) := ⟨n_prime⟩

/-! ## Facts about the constants, by evaluation -/

theorem two_lt_p : 2 < p := by decide +kernel

theorem three_lt_p : 3 < p := by decide +kernel

theorem b_lt_p : b < p := by decide +kernel

theorem p_mod_four : p % 4 = 3 := by decide +kernel

theorem n_pos : 0 < n := by decide +kernel

theorem n_lt_p : n < p := by decide +kernel

/-- The generator satisfies the executable curve check. -/
theorem onCurve_g : onCurve gx gy = true := by decide +kernel

/-- The executable scalar multiplication takes `G` to infinity at `n`: one kernel evaluation. -/
theorem jmul_n_g : (jmul p n g).z = 0 := by decide +kernel

/-! ## The curve, its points, and what a pair of numbers means -/

/-- The points of secp256k1 in Mathlib: the group of `y² = x³ + 7` over `ZMod p`. -/
abbrev Pt : Type := (curveOf ((b : ℕ) : ZMod p)).toAffine.Point

/-- The point of Mathlib's group that an affine pair of numbers stands for (zero if the pair is
not a point of the curve; `affPoint_eq_some` says what it is when the pair is one). -/
noncomputable def affPoint (x y : ℕ) : Pt := toPoint ((b : ℕ) : ZMod p) (jofAffine x y)

/-- The generator, in Mathlib's group. -/
noncomputable def G : Pt := affPoint gx gy

theorem two_ne_zero_p : (2 : ZMod p) ≠ 0 := by
  have := cast_ne_zero (p := p) (a := 2) two_lt_p (by decide)
  simpa using this

theorem three_ne_zero_p : (3 : ZMod p) ≠ 0 := by
  have := cast_ne_zero (p := p) (a := 3) three_lt_p (by decide)
  simpa using this

theorem b_ne_zero_p : ((b : ℕ) : ZMod p) ≠ 0 :=
  cast_ne_zero b_lt_p (by decide)

/-- A pair that passes the executable curve check is a valid triple. -/
theorem valid_of_onCurve {x y : ℕ} (h : onCurve x y = true) :
    Valid ((b : ℕ) : ZMod p) (jofAffine x y) := by
  simp only [onCurve, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hx, hy⟩, he⟩ := h
  have he' := congrArg (Nat.cast : ℕ → ZMod p) he
  simp only [cast_fmul, cast_fadd] at he'
  exact valid_jofAffine two_ne_zero_p three_ne_zero_p b_ne_zero_p hx hy (by linear_combination he')

/-- And the other way round: a valid affine pair passes the executable curve check. -/
theorem onCurve_of_valid {x y : ℕ} (hv : Valid ((b : ℕ) : ZMod p) (jofAffine x y)) :
    onCurve x y = true := by
  obtain ⟨hx, hy, he⟩ := equation_of_valid hv
  simp only [onCurve, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨hx, hy⟩, ?_⟩
  apply eq_of_cast_eq (fmul_lt prime_pos _ _) (fadd_lt prime_pos _ _)
  simp only [cast_fmul, cast_fadd]
  linear_combination he

/-- The constant of the curve, read in `ZMod p`, is the number 7. -/
theorem b_cast : ((b : ℕ) : ZMod p) = 7 := by simp [b]

/-- The executable curve check is the curve's equation, nothing more and nothing less: both
numbers below `p`, and `y² = x³ + 7` in `ZMod p`. -/
theorem onCurve_iff {x y : ℕ} :
    onCurve x y = true ↔ x < p ∧ y < p ∧ (y : ZMod p) ^ 2 = (x : ZMod p) ^ 3 + 7 := by
  rw [← b_cast]
  constructor
  · intro h
    exact equation_of_valid (valid_of_onCurve h)
  · rintro ⟨hx, hy, he⟩
    exact onCurve_of_valid
      (valid_jofAffine two_ne_zero_p three_ne_zero_p b_ne_zero_p hx hy he)

/-- The coordinates of a pair that passes the curve check are below `p`. -/
theorem lt_of_onCurve {x y : ℕ} (h : onCurve x y = true) : x < p ∧ y < p :=
  ⟨(valid_of_onCurve h).x_lt, (valid_of_onCurve h).y_lt⟩

/-- What a pair that passes the curve check means in Mathlib's group: the point `some x y _`
with the two numbers read in `ZMod p`. -/
theorem affPoint_eq_some {x y : ℕ} (h : onCurve x y = true) :
    ∃ hns : (curveOf ((b : ℕ) : ZMod p)).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
      affPoint x y = Affine.Point.some (x : ZMod p) (y : ZMod p) hns :=
  toPoint_jofAffine (valid_of_onCurve h)

/-- A pair that passes the curve check is not the group's zero. -/
theorem affPoint_ne_zero {x y : ℕ} (h : onCurve x y = true) : affPoint x y ≠ 0 :=
  toPoint_jofAffine_ne_zero (valid_of_onCurve h)

/-- Two pairs that pass the curve check and stand for the same point are the same pair. -/
theorem affPoint_injective {x y x' y' : ℕ} (h : onCurve x y = true) (h' : onCurve x' y' = true)
    (he : affPoint x y = affPoint x' y') : x = x' ∧ y = y' :=
  jofAffine_injective (valid_of_onCurve h) (valid_of_onCurve h') he

/-- The curve check misses no point: every element of Mathlib's group other than zero is the
meaning of a pair of numbers that passes `onCurve`. (With `affPoint_injective`: the pairs that
pass `onCurve` are exactly the points of the curve other than the point at infinity.) -/
theorem exists_affPoint {P : Pt} (hP : P ≠ 0) :
    ∃ x y : ℕ, onCurve x y = true ∧ affPoint x y = P := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    have : NeZero p := ⟨p_prime.ne_zero⟩
    have hx : ((x.val : ℕ) : ZMod p) = x := ZMod.natCast_zmod_val x
    have hy : ((y.val : ℕ) : ZMod p) = y := ZMod.natCast_zmod_val y
    have he : ((y.val : ℕ) : ZMod p) ^ 2 = ((x.val : ℕ) : ZMod p) ^ 3 + ((b : ℕ) : ZMod p) := by
      rw [hx, hy]
      exact (equation_curveOf _ x y).mp h.1
    have hv := valid_jofAffine two_ne_zero_p three_ne_zero_p b_ne_zero_p x.val_lt y.val_lt he
    refine ⟨x.val, y.val, onCurve_of_valid hv, ?_⟩
    obtain ⟨h', e⟩ := toPoint_jofAffine hv
    rw [show affPoint x.val y.val = toPoint ((b : ℕ) : ZMod p) (jofAffine x.val y.val) from rfl,
      e, Affine.Point.some.injEq]
    exact ⟨hx, hy⟩

/-! ## The generator -/

theorem valid_g : Valid ((b : ℕ) : ZMod p) g := valid_of_onCurve onCurve_g

/-- `n • G = 0` in Mathlib's group. -/
theorem n_smul_G : n • G = 0 := by
  have h := toPoint_jmul (b := ((b : ℕ) : ZMod p)) valid_g n
  rw [toPoint_of_z_eq_zero jmul_n_g] at h
  exact h.symm

/-- The generator is not the group's zero. -/
theorem G_ne_zero : G ≠ 0 := affPoint_ne_zero onCurve_g

/-! ## The lift of an `x` -/

theorem modPow_lt {m : ℕ} (hm : 0 < m) (a e : ℕ) : modPow a e m < m := by
  rw [Requirements.modPow_eq]
  exact Nat.mod_lt _ hm

/-- What `liftX` returns is a point of the curve with the `x` and the parity that were asked. -/
theorem liftX_sound {x odd x' y' : ℕ} (h : liftX x odd = some (x', y')) :
    x' = x ∧ y' % 2 = odd ∧ onCurve x' y' = true := by
  have hp : 0 < p := prime_pos
  simp only [liftX] at h
  split at h
  next hx =>
    split at h
    next hsq =>
      have hsq' := congrArg (Nat.cast : ℕ → ZMod p) hsq
      simp only [cast_fmul, cast_fadd] at hsq'
      split at h
      next hpar =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨rfl, hpar, ?_⟩
        simp only [onCurve, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨⟨hx, modPow_lt hp _ _⟩, hsq⟩
      next hnpar =>
        split at h
        next hpar =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨rfl, hpar, ?_⟩
          simp only [onCurve, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          refine ⟨⟨hx, fsub_lt hp _ _⟩, ?_⟩
          apply eq_of_cast_eq (fmul_lt hp _ _) (fadd_lt hp _ _)
          simp only [cast_fmul, cast_fadd, cast_fsub hp, Nat.cast_zero]
          linear_combination hsq'
        next => exact absurd h (by simp)
    next => exact absurd h (by simp)
  next => exact absurd h (by simp)

/-- If `y² = c` in `ZMod p`, the candidate `c ^ ((p+1)/4)` is `y` or `-y`. Uses `p % 4 = 3`. -/
theorem sqrt_candidate {c y : ℕ} (h : (y : ZMod p) * y = (c : ZMod p)) :
    ((modPow c ((p + 1) / 4) p : ℕ) : ZMod p) = y ∨
      ((modPow c ((p + 1) / 4) p : ℕ) : ZMod p) = -(y : ZMod p) := by
  have hsq : ((modPow c ((p + 1) / 4) p : ℕ) : ZMod p) ^ 2 = (y : ZMod p) ^ 2 := by
    have hpow : ((c : ZMod p) ^ ((p + 1) / 4)) ^ 2 = (y : ZMod p) ^ (p + 1) := by
      rw [← h, ← pow_two, ← pow_mul, ← pow_mul]
      -- the two exponents are closed numbers: `congr` closes `2 * ((p + 1) / 4) * 2 = p + 1` itself
      congr 1
    rw [Requirements.modPow_cast, hpow, pow_succ (y : ZMod p) p, ZMod.pow_card, pow_two]
  have hfac : (((modPow c ((p + 1) / 4) p : ℕ) : ZMod p) - y) *
      (((modPow c ((p + 1) / 4) p : ℕ) : ZMod p) + y) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h1
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h1)

/-- `liftX` finds every point of the curve: given the `x` and the parity of the `y` of a point
that passes the curve check, it returns that point. -/
theorem liftX_complete {x y : ℕ} (h : onCurve x y = true) : liftX x (y % 2) = some (x, y) := by
  have hp : 0 < p := prime_pos
  have h4 := p_mod_four
  simp only [onCurve, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hx, hy⟩, he⟩ := h
  have he' := congrArg (Nat.cast : ℕ → ZMod p) he
  rw [cast_fmul] at he'
  have hy0lt : modPow (fadd p (fmul p x (fmul p x x)) b) ((p + 1) / 4) p < p := modPow_lt hp _ _
  have hcand := sqrt_candidate he'
  -- the candidate passes the check
  have hsq : fmul p (modPow (fadd p (fmul p x (fmul p x x)) b) ((p + 1) / 4) p)
      (modPow (fadd p (fmul p x (fmul p x x)) b) ((p + 1) / 4) p) =
        fadd p (fmul p x (fmul p x x)) b := by
    apply eq_of_cast_eq (fmul_lt hp _ _) (fadd_lt hp _ _)
    rw [cast_fmul, ← he']
    rcases hcand with h1 | h1
    · rw [h1]
    · rw [h1]
      ring
  -- the choice between the two roots gives back `y`
  have hsel : (if modPow (fadd p (fmul p x (fmul p x x)) b) ((p + 1) / 4) p % 2 = y % 2
      then modPow (fadd p (fmul p x (fmul p x x)) b) ((p + 1) / 4) p
      else fsub p 0 (modPow (fadd p (fmul p x (fmul p x x)) b) ((p + 1) / 4) p)) = y := by
    by_cases hyy : modPow (fadd p (fmul p x (fmul p x x)) b) ((p + 1) / 4) p = y
    · rw [hyy]
      simp
    · have hneg : ((modPow (fadd p (fmul p x (fmul p x x)) b) ((p + 1) / 4) p : ℕ) : ZMod p) =
          -(y : ZMod p) := by
        rcases hcand with h1 | h1
        · exact absurd (eq_of_cast_eq hy0lt hy h1) hyy
        · exact h1
      have hdvd : p ∣ modPow (fadd p (fmul p x (fmul p x x)) b) ((p + 1) / 4) p + y := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, hneg]
        ring
      have hsum : modPow (fadd p (fmul p x (fmul p x x)) b) ((p + 1) / 4) p + y = p :=
        Nat.eq_of_dvd_of_lt_two_mul (by omega) hdvd (by omega)
      have hpar : ¬ modPow (fadd p (fmul p x (fmul p x x)) b) ((p + 1) / 4) p % 2 = y % 2 := by
        omega
      rw [ite_eq_right hpar, fsub, Nat.mod_eq_of_lt hy0lt]
      have hsub : p - modPow (fadd p (fmul p x (fmul p x x)) b) ((p + 1) / 4) p = y := by omega
      rw [hsub, Nat.zero_add, Nat.mod_eq_of_lt hy]
  simp only [liftX, hx, ↓reduceIte, hsq, hsel]

/-- A point of the curve is determined by its `x` and the parity of its `y`. -/
theorem y_unique {x y y' : ℕ} (h : onCurve x y = true) (h' : onCurve x y' = true)
    (hpar : y % 2 = y' % 2) : y = y' := by
  have e := liftX_complete h
  rw [hpar, liftX_complete h'] at e
  exact (Prod.mk.inj (Option.some.inj e)).2.symm

end Checker.Secp256k1
