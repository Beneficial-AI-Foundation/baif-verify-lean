/-
The number of points of secp256k1, without counting points, and with no hypothesis.

Mathlib (at this commit) has the group law on the points of a Weierstrass curve, but no count of
the points of a curve over a finite field and no Hasse bound. Neither is needed for secp256k1:

* the group has at most `2 * p + 1` elements (one `x` has at most two `y`), and `2 * p + 1 < 3 * n`;
* `G ≠ 0` and `n • G = 0` (`CheckerProofs/Secp256k1Curve.lean`), and `n` is prime, so `n` divides
  the number of elements, which is therefore `n` or `2 * n`;
* `2 * n` would give a point of order 2 (Cauchy), that is a point with `y = 0`, that is an `x`
  with `x ^ 3 = -7`; but `-7` is not a cube modulo `p`, because `(-7) ^ ((p - 1) / 3) ≠ 1`
  (evaluated by the kernel with `Checker.modPow`).

So the curve has exactly `n` points, every point is killed by `n`, and scalars may be reduced
modulo `n` on every point. The argument is specific to this curve: it needs `2 * p + 1 < 3 * n`,
that `-7` is not a cube modulo `p`, and `n` prime. The requirements MC4.1 and MC4.2
(`CheckerProofs/Requirements.lean`) name theorems of this file.

A proof file of the Mathlib package: never linked into the WebAssembly module.
-/
module

public import PROOF.CheckerProofs.Secp256k1Curve
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.SetTheory.Cardinal.NatCard

public section

namespace Checker.Secp256k1

open Checker.Curve Checker.Requirements WeierstrassCurve

/-! ## Any finite commutative group -/

/-- A finite commutative group with an element of prime order `m`, fewer than `3 * m` elements
and no element of order 2 has exactly `m` elements. -/
theorem card_eq_of_prime_order {A : Type*} [AddCommGroup A] [Finite A] {m : ℕ} (hm : m.Prime)
    {g : A} (hg : g ≠ 0) (hmg : m • g = 0) (hcard : Nat.card A < 3 * m)
    (h2 : ∀ x : A, 2 • x = 0 → x = 0) : Nat.card A = m := by
  have : Fact m.Prime := ⟨hm⟩
  have hord : addOrderOf g = m := addOrderOf_eq_prime hmg hg
  obtain ⟨k, hk⟩ : m ∣ Nat.card A := hord ▸ addOrderOf_dvd_natCard g
  have hpos : 0 < Nat.card A := Nat.card_pos
  have hk3 : k < 3 := by
    by_contra h
    have : m * 3 ≤ m * k := Nat.mul_le_mul_left m (Nat.le_of_not_lt h)
    omega
  have hk2 : k ≠ 2 := by
    rintro rfl
    have hdvd : 2 ∣ Nat.card A := ⟨m, by rw [hk, mul_comm]⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' 2 hdvd
    have hx0 : x = 0 := h2 x (hx ▸ addOrderOf_nsmul_eq_zero x)
    rw [hx0, addOrderOf_zero] at hx
    omega
  interval_cases k <;> omega

/-! ## secp256k1: no point of order 2 -/

/-- The equation of the curve, in `ZMod p`. -/
theorem equation_iff (x y : ZMod p) :
    (curveOf ((b : ℕ) : ZMod p)).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + ((b : ℕ) : ZMod p) :=
  equation_curveOf _ x y

/-- `-b` (that is `-7`) is not a cube modulo `p`. -/
theorem cube_ne_neg_b (x : ZMod p) : x ^ 3 ≠ -((b : ℕ) : ZMod p) := by
  intro h
  have : NeZero p := ⟨p_prime.ne_zero⟩
  have : Fact (1 < p) := ⟨p_prime.one_lt⟩
  have hx : x ≠ 0 := by
    rintro rfl
    have h' : -((b : ℕ) : ZMod p) = 0 := by
      rw [← h]
      exact zero_pow (by decide)
    exact b_ne_zero_p (neg_eq_zero.mp h')
  have h1 : (-((b : ℕ) : ZMod p)) ^ ((p - 1) / 3) = 1 := by
    rw [← h, ← pow_mul, show 3 * ((p - 1) / 3) = p - 1 by decide +kernel,
      ZMod.pow_card_sub_one_eq_one hx]
  have hcast : ((p - b : ℕ) : ZMod p) = -((b : ℕ) : ZMod p) := by
    rw [Nat.cast_sub b_lt_p.le, ZMod.natCast_self, zero_sub]
  have hv : modPow (p - b) ((p - 1) / 3) p = 1 := by
    rw [modPow_eq_val, hcast, h1, ZMod.val_one]
  exact absurd hv (by decide +kernel)

/-- No point of the curve has `y = 0`. (So the two square roots of `x ^ 3 + 7` are different,
and, `p` being odd, one is even and one is odd: the parity bit of a signature picks one.) -/
theorem y_ne_zero {x y : ZMod p} (h : y ^ 2 = x ^ 3 + ((b : ℕ) : ZMod p)) : y ≠ 0 := by
  rintro rfl
  exact cube_ne_neg_b x (by linear_combination -h)

/-- The curve has no point of order 2. -/
theorem eq_zero_of_two_nsmul (P : Pt) (h : 2 • P = 0) : P = 0 := by
  rw [two_nsmul, add_eq_zero_iff_eq_neg] at h
  cases P with
  | zero => rfl
  | some x y hxy =>
    exfalso
    rw [Affine.Point.neg_some] at h
    injection h with _ hy
    have hneg : y = -y := by
      simp only [Affine.negY, curveOf_a₁, curveOf_a₃] at hy
      linear_combination hy
    have h2 : (2 : ZMod p) * y = 0 := by linear_combination hneg
    exact y_ne_zero ((equation_iff x y).mp hxy.1) ((mul_eq_zero.mp h2).resolve_left two_ne_zero_p)

/-! ## secp256k1: at most `2 * p + 1` points -/

/-- A point as `none` (the point at infinity) or its `x` and which half of `0 … p - 1` its `y`
lies in. Used only to count: it is injective. -/
def pointCode : Pt → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ p / 2))

theorem pointCode_injective : Function.Injective pointCode := by
  have : NeZero p := ⟨p_prime.ne_zero⟩
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [pointCode] at h
  · simp [pointCode] at h
  · simp only [pointCode, Option.some.injEq, Prod.mk.injEq, decide_eq_decide] at h
    obtain ⟨rfl, hy⟩ := h
    have e₁ := (equation_iff x₁ y₁).mp h₁.1
    have e₂ := (equation_iff x₁ y₂).mp h₂.1
    have hmul : (y₁ - y₂) * (y₁ + y₂) = 0 := by linear_combination e₁ - e₂
    rcases mul_eq_zero.mp hmul with h | h
    · obtain rfl : y₁ = y₂ := sub_eq_zero.mp h
      rfl
    · have hneg : y₁ = -y₂ := eq_neg_of_add_eq_zero_left h
      by_cases h0 : y₂ = 0
      · subst h0
        obtain rfl : y₁ = 0 := by simpa using hneg
        rfl
      · exfalso
        have hv : y₁.val = p - y₂.val := by rw [hneg, ZMod.neg_val, ite_eq_right h0]
        have hlt : y₂.val < p := y₂.val_lt
        have hpos : 0 < y₂.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero y₂).mpr h0)
        have hodd : p % 2 = 1 := by decide +kernel
        rw [hv] at hy
        omega

instance : Finite Pt := Finite.of_injective pointCode pointCode_injective

/-- The curve has at most `2 * p + 1` points. -/
theorem card_point_le : Nat.card Pt ≤ 2 * p + 1 := by
  have h := Nat.card_le_card_of_injective pointCode pointCode_injective
  rwa [Finite.card_option, Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, mul_comm] at h

/-! ## secp256k1: the order of the group, with no hypothesis -/

/-- secp256k1 has exactly `n` points (the point at infinity included). -/
theorem card_point : Nat.card Pt = n :=
  card_eq_of_prime_order n_prime G_ne_zero n_smul_G
    (Nat.lt_of_le_of_lt card_point_le (by decide +kernel)) eq_zero_of_two_nsmul

/-- Every point of secp256k1 is killed by `n`. -/
theorem n_nsmul (P : Pt) : n • P = 0 := by
  rw [← card_point]
  exact card_nsmul_eq_zero'

/-- On every point of secp256k1, a scalar may be reduced modulo `n`. -/
theorem mod_nsmul (k : ℕ) (P : Pt) : (k % n) • P = k • P :=
  (nsmul_mod' (n_nsmul P) k).symm

/-- Two scalars with the same remainder modulo `n` give the same multiple of every point. -/
theorem nsmul_congr {k k' : ℕ} (h : k % n = k' % n) (P : Pt) : k • P = k' • P :=
  nsmul_congr_mod (n_nsmul P) h

/-- The group of points of secp256k1 is cyclic (a group of prime order). -/
theorem isAddCyclic_point : IsAddCyclic Pt :=
  isAddCyclic_of_prime_card card_point

/-- Every point of secp256k1 other than the point at infinity has order exactly `n`. -/
theorem addOrderOf_point {P : Pt} (hP : P ≠ 0) : addOrderOf P = n :=
  addOrderOf_eq_prime (n_nsmul P) hP

/-- A multiple of a point other than infinity is infinity exactly when `n` divides the scalar. -/
theorem nsmul_eq_zero_iff_dvd {k : ℕ} {P : Pt} (hP : P ≠ 0) : k • P = 0 ↔ n ∣ k := by
  rw [← addOrderOf_point hP]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.symm

/-- Every point of secp256k1 is a multiple `k • G` of the generator, with `k < n`. -/
theorem exists_nsmul_G (P : Pt) : ∃ k : ℕ, k < n ∧ k • G = P := by
  obtain ⟨k, hk⟩ := (AddSubmonoid.mem_multiples_iff P G).mp
    (mem_multiples_of_prime_card card_point G_ne_zero)
  exact ⟨k % n, Nat.mod_lt _ n_pos, by rw [mod_nsmul, hk]⟩

end Checker.Secp256k1
