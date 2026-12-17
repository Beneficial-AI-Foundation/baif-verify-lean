/- Public requirements for the checker. The statements are about the Lean definitions. -/
module

public import PROOF.CheckerProofs.Secp256k1Recover
public import PROOF.CheckerProofs.TransactionGroup
public import PROOF.CheckerProofs.Fips202.Bridge

public section

namespace Checker.Requirements

/-! ## The two primes -/

/-- **MP1** The modulus `p` of secp256k1's field, as `Checker.Secp256k1.p` defines it, is prime. -/
theorem secp256k1_p_prime : Nat.Prime Secp256k1.p :=
  Secp256k1.p_prime

/-- **MP2** The order `n` of secp256k1's generator, as `Checker.Secp256k1.n` defines it, is
prime. -/
theorem secp256k1_n_prime : Nat.Prime Secp256k1.n :=
  Secp256k1.n_prime

/-! ## The field operations, for any modulus -/

/-- **MF1.1** For every modulus `p`, `fadd p a b` read in `ZMod p` is `a + b`. -/
theorem curve_cast_fadd (p a b : ℕ) :
    ((Curve.fadd p a b : ℕ) : ZMod p) = (a : ZMod p) + (b : ZMod p) :=
  Curve.cast_fadd a b

/-- **MF1.2** For every modulus `p`, `fmul p a b` read in `ZMod p` is `a * b`. -/
theorem curve_cast_fmul (p a b : ℕ) :
    ((Curve.fmul p a b : ℕ) : ZMod p) = (a : ZMod p) * (b : ZMod p) :=
  Curve.cast_fmul a b

/-- **MF1.3** For every modulus `p` above zero, `fsub p a b` read in `ZMod p` is `a - b`. The
hypothesis is met by every modulus but 0, secp256k1's `p` among them. -/
theorem curve_cast_fsub (p a b : ℕ) (hp : 0 < p) :
    ((Curve.fsub p a b : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) :=
  Curve.cast_fsub hp a b

/-- **MF1.4** For a prime `p` and a number `a` that is not zero in `ZMod p`, `finv p a` read in
`ZMod p` is the inverse of `a`. The hypotheses are met by secp256k1's `p` (MP1; the instance
`Secp256k1.fact_p_prime`) with `a = 1`, which is not zero in the field `ZMod p` (Mathlib's
`one_ne_zero`). -/
theorem curve_cast_finv (p : ℕ) [Fact p.Prime] (a : ℕ) (ha : (a : ZMod p) ≠ 0) :
    ((Curve.finv p a : ℕ) : ZMod p) = (a : ZMod p)⁻¹ :=
  Curve.cast_finv ha

/-! ## Doubling, addition and scalar multiplication, for any prime and any `b` -/

/-- **MJ1** For a prime `p`, any `b` in `ZMod p` and a triple `P` that is `Valid` for `b`, the
triple that `jdbl p P` returns stands for `P + P` in Mathlib's group of `y² = x³ + b`. That the
returned triple is itself `Valid` is MJ1b. Each hypothesis is met by some input: `Fact p.Prime` by
secp256k1's `p` (MP1; the instance `Secp256k1.fact_p_prime`, CheckerProofs/Secp256k1Curve.lean), and
`Valid b P`, for every prime `p` and every `b`, by the point at infinity `jinf` (`Curve.valid_jinf`,
CheckerProofs/CurveJacobian.lean, line 182), and for secp256k1's `p` and `b = 7` by the generator
`g` (`Secp256k1.valid_g`, CheckerProofs/Secp256k1Curve.lean, line 165, from `valid_of_onCurve` and
the kernel-checked `onCurve_g`). -/
theorem curve_toPoint_jdbl (p : ℕ) [Fact p.Prime] (b : ZMod p) (P : Curve.JPoint)
    (hP : Curve.Valid b P) :
    Curve.toPoint b (Curve.jdbl p P) = Curve.toPoint b P + Curve.toPoint b P :=
  Curve.toPoint_jdbl hP

/-- **MJ1b** For a prime `p`, any `b` in `ZMod p` and a triple `P` that is `Valid` for `b`, the
triple that `jdbl p P` returns is `Valid` for `b`: its three numbers are below `p` and, read in
`ZMod p`, are a nonsingular point of `y² = x³ + b` in Mathlib's Jacobian coordinates. MJ1 alone
would also hold of a returned triple that is not a point of the curve and stands for the zero of
the group (Mathlib's `toAffine` gives zero for such a triple); MJ1b rules that out. The
hypotheses are met as for MJ1 (`jinf`, `g`). -/
theorem curve_valid_jdbl (p : ℕ) [Fact p.Prime] (b : ZMod p) (P : Curve.JPoint)
    (hP : Curve.Valid b P) :
    Curve.Valid b (Curve.jdbl p P) :=
  Curve.valid_jdbl hP

/-- **MJ2** For a prime `p`, any `b` in `ZMod p` and two triples `P` and `Q` that are `Valid` for
`b`, the triple that `jadd p P Q` returns is `Valid` for `b` and stands for `P + Q` in Mathlib's
group of `y² = x³ + b`. There is no other hypothesis: either point may be the point at infinity, and
the two may be equal or opposite. Each hypothesis is met by some input: `Fact p.Prime` by
secp256k1's `p` (MP1; the instance `Secp256k1.fact_p_prime`, CheckerProofs/Secp256k1Curve.lean), and
`Valid b P` and `Valid b Q`, for every prime `p` and every `b`, by the point at infinity `jinf`
(`Curve.valid_jinf`, CheckerProofs/CurveJacobian.lean, line 182), and for secp256k1's `p` and `b =
7` by the generator `g` (`Secp256k1.valid_g`, CheckerProofs/Secp256k1Curve.lean, line 165, from
`valid_of_onCurve` and the kernel-checked `onCurve_g`). -/
theorem curve_jadd_spec (p : ℕ) [Fact p.Prime] (b : ZMod p) (P Q : Curve.JPoint)
    (hP : Curve.Valid b P) (hQ : Curve.Valid b Q) :
    Curve.Valid b (Curve.jadd p P Q) ∧
      Curve.toPoint b (Curve.jadd p P Q) = Curve.toPoint b P + Curve.toPoint b Q :=
  Curve.jadd_spec hP hQ

/-- **MJ3** For a prime `p`, any `b` in `ZMod p`, a triple `P` that is `Valid` for `b` and every
number `k`, the triple that `jmul p k P` returns stands for `k • P` in Mathlib's group of `y² = x³ +
b`. That the returned triple is itself `Valid` is MJ3b. Each hypothesis is met by some input: `Fact
p.Prime` by secp256k1's `p` (MP1; the instance `Secp256k1.fact_p_prime`,
CheckerProofs/Secp256k1Curve.lean), and `Valid b P`, for every prime `p` and every `b`, by the point
at infinity `jinf` (`Curve.valid_jinf`, CheckerProofs/CurveJacobian.lean, line 182), and for
secp256k1's `p` and `b = 7` by the generator `g` (`Secp256k1.valid_g`,
CheckerProofs/Secp256k1Curve.lean, line 165, from `valid_of_onCurve` and the kernel-checked
`onCurve_g`). -/
theorem curve_toPoint_jmul (p : ℕ) [Fact p.Prime] (b : ZMod p) (P : Curve.JPoint)
    (hP : Curve.Valid b P) (k : ℕ) :
    Curve.toPoint b (Curve.jmul p k P) = k • Curve.toPoint b P :=
  Curve.toPoint_jmul hP k

/-- **MJ3b** For a prime `p`, any `b` in `ZMod p`, a triple `P` that is `Valid` for `b` and every
number `k`, the triple that `jmul p k P` returns is `Valid` for `b`. As MJ1b for MJ1, this rules
out that MJ3 holds of a returned triple that is not a point of the curve. The hypotheses are met
as for MJ3 (`jinf`, `g`). -/
theorem curve_valid_jmul (p : ℕ) [Fact p.Prime] (b : ZMod p) (P : Curve.JPoint)
    (hP : Curve.Valid b P) (k : ℕ) :
    Curve.Valid b (Curve.jmul p k P) :=
  Curve.valid_jmul hP k

/-! ## The conversion to affine coordinates, for any prime and any `b` -/

/-- **MA1.1** For a prime `p`, any `b` in `ZMod p` and a triple `P` that is `Valid` for `b`: if
`toAffine p P` returns a pair `(x, y)`, the triple `(x, y, 1)` is `Valid` for `b` and stands for
the same point as `P` in Mathlib's group of `y² = x³ + b`. The hypotheses are met by
secp256k1's `p` (MP1) and `b = 7` with the generator `g`, which is `jofAffine gx gy`: it is
`Valid` (`Secp256k1.valid_g`, CheckerProofs/Secp256k1Curve.lean, line 165) and stands for `G`
(`affPoint gx gy` is defined as `toPoint` of that triple, Secp256k1Curve.lean, lines 72-75),
which is not zero (MC3.2), so by MA1.2 `toAffine p g` returns a pair. -/
theorem curve_toAffine_eq_some (p : ℕ) [Fact p.Prime] (b : ZMod p) (P : Curve.JPoint)
    (hP : Curve.Valid b P) (x y : ℕ) (h : Curve.toAffine p P = some (x, y)) :
    Curve.Valid b (Curve.jofAffine x y) ∧
      Curve.toPoint b (Curve.jofAffine x y) = Curve.toPoint b P :=
  Curve.toAffine_eq_some hP h

/-- **MA1.2** For a prime `p`, any `b` in `ZMod p` and a triple `P` that is `Valid` for `b`,
`toAffine p P` returns nothing exactly when `P` stands for the zero of Mathlib's group of `y² = x³ +
b` (the point at infinity). Each hypothesis is met by some input: `Fact p.Prime` by secp256k1's `p`
(MP1; the instance `Secp256k1.fact_p_prime`, CheckerProofs/Secp256k1Curve.lean), and `Valid b P`,
for every prime `p` and every `b`, by the point at infinity `jinf` (`Curve.valid_jinf`,
CheckerProofs/CurveJacobian.lean, line 182), and for secp256k1's `p` and `b = 7` by the generator
`g` (`Secp256k1.valid_g`, CheckerProofs/Secp256k1Curve.lean, line 165, from `valid_of_onCurve` and
the kernel-checked `onCurve_g`). -/
theorem curve_toAffine_eq_none_iff (p : ℕ) [Fact p.Prime] (b : ZMod p) (P : Curve.JPoint)
    (hP : Curve.Valid b P) :
    Curve.toAffine p P = none ↔ Curve.toPoint b P = 0 :=
  Curve.toAffine_eq_none_iff hP

/-! ## secp256k1: the curve check, and what a pair of numbers stands for -/

/-- **MC1** A pair `(x, y)` passes `onCurve` exactly when both numbers are below `p` and
`y² = x³ + 7` in `ZMod p`. -/
theorem secp256k1_onCurve_iff (x y : ℕ) :
    Secp256k1.onCurve x y = true ↔
      x < Secp256k1.p ∧ y < Secp256k1.p ∧
        (y : ZMod Secp256k1.p) ^ 2 = (x : ZMod Secp256k1.p) ^ 3 + 7 :=
  Secp256k1.onCurve_iff

/-- **MC2.1** For a pair `(x, y)` that passes `onCurve`, `affPoint x y` is Mathlib's point
`some x y` of the curve `y² = x³ + 7` over `ZMod p`, with the two numbers read in `ZMod p` (and
a proof that the point is nonsingular). The hypothesis is met by the generator, `(gx, gy)`
. -/
theorem secp256k1_affPoint_eq_some (x y : ℕ) (h : Secp256k1.onCurve x y = true) :
    ∃ hns : (Curve.curveOf ((Secp256k1.b : ℕ) : ZMod Secp256k1.p)).toAffine.Nonsingular
        (x : ZMod Secp256k1.p) (y : ZMod Secp256k1.p),
      Secp256k1.affPoint x y =
        WeierstrassCurve.Affine.Point.some (x : ZMod Secp256k1.p) (y : ZMod Secp256k1.p) hns :=
  Secp256k1.affPoint_eq_some h

/-- **MC2.2** Two pairs that pass `onCurve` and stand for the same point of `Pt` are the same
pair of numbers. The hypotheses are met by the generator `(gx, gy)` taken twice (`onCurve_g`). -/
theorem secp256k1_affPoint_injective (x y x' y' : ℕ) (h : Secp256k1.onCurve x y = true)
    (h' : Secp256k1.onCurve x' y' = true) (he : Secp256k1.affPoint x y = Secp256k1.affPoint x' y') :
    x = x' ∧ y = y' :=
  Secp256k1.affPoint_injective h h' he

/-- **MC2.3** Every point of `Pt` other than its zero is `affPoint x y` for a pair `(x, y)` that
passes `onCurve`. The hypothesis is met by `G` (MC3.2). -/
theorem secp256k1_exists_affPoint (P : Secp256k1.Pt) (hP : P ≠ 0) :
    ∃ x y : ℕ, Secp256k1.onCurve x y = true ∧ Secp256k1.affPoint x y = P :=
  Secp256k1.exists_affPoint hP

/-! ## secp256k1: the generator -/

/-- **MC3.1** `n • G = 0` in `Pt`. -/
theorem secp256k1_n_smul_G : Secp256k1.n • Secp256k1.G = 0 :=
  Secp256k1.n_smul_G

/-- **MC3.2** `G` is not the zero of `Pt`. -/
theorem secp256k1_G_ne_zero : Secp256k1.G ≠ 0 :=
  Secp256k1.G_ne_zero

/-! ## secp256k1: the number of points -/

/-- **MC4.1** `Pt` has exactly `n` elements, its zero (the point at infinity) included. -/
theorem secp256k1_card_point : Nat.card Secp256k1.Pt = Secp256k1.n :=
  Secp256k1.card_point

/-- **MC4.2** Every point `P` of `Pt` has `n • P = 0`. -/
theorem secp256k1_n_nsmul (P : Secp256k1.Pt) : Secp256k1.n • P = 0 :=
  Secp256k1.n_nsmul P

/-! ## secp256k1: the point with a given `x` and parity -/

/-- **ML1.1** If `liftX x odd` returns a pair `(x', y')`, then `x' = x`, `y' % 2 = odd`, and
`(x', y')` passes `onCurve`. The hypothesis is met by the generator: `liftX gx (gy % 2)` returns
`(gx, gy)` (ML1.2 with `onCurve_g`). -/
theorem secp256k1_liftX_sound (x odd x' y' : ℕ) (h : Secp256k1.liftX x odd = some (x', y')) :
    x' = x ∧ y' % 2 = odd ∧ Secp256k1.onCurve x' y' = true :=
  Secp256k1.liftX_sound h

/-- **ML1.2** For a pair `(x, y)` that passes `onCurve`, `liftX x (y % 2)` returns `(x, y)`. The
hypothesis is met by the generator `(gx, gy)` (`onCurve_g`). -/
theorem secp256k1_liftX_complete (x y : ℕ) (h : Secp256k1.onCurve x y = true) :
    Secp256k1.liftX x (y % 2) = some (x, y) :=
  Secp256k1.liftX_complete h

/-! ## secp256k1: public-key recovery

In MR1 to MR5, `Q` is `affPoint qx qy` and `R` is `affPoint r ry`: the point whose `x` is
exactly `r`. -/

/-- **MR1** `recover r s v z` returns the pair `(qx, qy)` exactly when `0 < r < n`,
`0 < s < n`, `(qx, qy)` passes `onCurve`, and there is an `ry` with `ry % 2 = v` such that
`(r, ry)` passes `onCurve` and `r • Q = s • R - z • G` in `Pt`. (Outside the statement: that
this is the equation of an ECDSA signature `(r, s)` of `z` under the key `Q`.) -/
theorem secp256k1_recover_eq_some_iff (r s v z qx qy : ℕ) :
    Secp256k1.recover r s v z = some (qx, qy) ↔
      0 < r ∧ r < Secp256k1.n ∧ 0 < s ∧ s < Secp256k1.n ∧ Secp256k1.onCurve qx qy = true ∧
        ∃ ry : ℕ, ry % 2 = v ∧ Secp256k1.onCurve r ry = true ∧
          r • Secp256k1.affPoint qx qy = s • Secp256k1.affPoint r ry - z • Secp256k1.G :=
  Secp256k1.recover_eq_some_iff

theorem secp256k1_recover_sound (r s v z qx qy : ℕ)
    (h : Secp256k1.recover r s v z = some (qx, qy)) :
    ∃ ry : ℕ, ry % 2 = v ∧ Secp256k1.onCurve r ry = true ∧ Secp256k1.onCurve qx qy = true ∧
      r • Secp256k1.affPoint qx qy = s • Secp256k1.affPoint r ry - z • Secp256k1.G :=
  Secp256k1.recover_sound h

theorem secp256k1_recover_verifies (r s v z qx qy : ℕ)
    (h : Secp256k1.recover r s v z = some (qx, qy)) :
    ∃ ry : ℕ, ry % 2 = v ∧ Secp256k1.onCurve r ry = true ∧ Secp256k1.onCurve qx qy = true ∧
      Curve.fmul Secp256k1.n z (Curve.finv Secp256k1.n s) • Secp256k1.G +
          Curve.fmul Secp256k1.n r (Curve.finv Secp256k1.n s) • Secp256k1.affPoint qx qy =
        Secp256k1.affPoint r ry :=
  Secp256k1.recover_verifies h

theorem secp256k1_recover_complete (r s v z ry : ℕ) (hr0 : 0 < r) (hrn : r < Secp256k1.n)
    (hs0 : 0 < s) (hsn : s < Secp256k1.n) (hon : Secp256k1.onCurve r ry = true)
    (hpar : ry % 2 = v) (hne : s • Secp256k1.affPoint r ry ≠ z • Secp256k1.G) :
    ∃ qx qy : ℕ, Secp256k1.recover r s v z = some (qx, qy) :=
  Secp256k1.recover_complete hr0 hrn hs0 hsn hon hpar hne

theorem secp256k1_recover_of_verifies (r s z ry qx qy : ℕ) (hr0 : 0 < r)
    (hrn : r < Secp256k1.n) (hs0 : 0 < s) (hsn : s < Secp256k1.n)
    (hon : Secp256k1.onCurve r ry = true) (hQ : Secp256k1.onCurve qx qy = true)
    (h : Curve.fmul Secp256k1.n z (Curve.finv Secp256k1.n s) • Secp256k1.G +
        Curve.fmul Secp256k1.n r (Curve.finv Secp256k1.n s) • Secp256k1.affPoint qx qy =
      Secp256k1.affPoint r ry) :
    Secp256k1.recover r s (ry % 2) z = some (qx, qy) :=
  Secp256k1.recover_of_verifies hr0 hrn hs0 hsn hon hQ h

/-! ## Requirement 6, the Mathlib half: the transaction's signature in Mathlib's group

In R6.5 and R6.2, `Q` is `affPoint qx qy`, `R` is `affPoint f.r ry` (the point whose `x` is
exactly `f.r`), `z` is `Transaction.signingHash f` and `n` is `Secp256k1.n`. R6.1 and R6.1b of
Checker/Requirements.lean are the core half: they say that `check` accepts only what `decodeTx`
accepts with the sender `snd`, what else it requires of the fields, and what it returns, in terms
of `Secp256k1.recover`. Requirement 6 is R6.2 read together with R6.1 and R6.1b; neither half
alone is requirement 6. -/

theorem decodeTx_sender_in_group (raw : List UInt8) (f : Transaction.TxFields) (a : List UInt8)
    (h : Transaction.decodeTx raw = .ok (f, a)) :
    ∃ qx qy ry : ℕ,
      Secp256k1.onCurve qx qy = true ∧ Secp256k1.onCurve f.r ry = true ∧ ry % 2 = f.v ∧
      f.r • Secp256k1.affPoint qx qy =
        f.s • Secp256k1.affPoint f.r ry - Transaction.signingHash f • Secp256k1.G ∧
      0 < f.s ∧ f.s < Secp256k1.n ∧
      ((Transaction.signingHash f : ZMod Secp256k1.n) / (f.s : ZMod Secp256k1.n)).val •
          Secp256k1.G +
        ((f.r : ZMod Secp256k1.n) / (f.s : ZMod Secp256k1.n)).val • Secp256k1.affPoint qx qy =
        Secp256k1.affPoint f.r ry ∧
      Secp256k1.address qx qy = a :=
  Transaction.decodeTx_sender_on_curve h

theorem check_sender_in_group (raw : List UInt8) (c : ℕ) (snd : List UInt8)
    (e : Option (List UInt8)) (t : Transaction.Checked)
    (h : Transaction.check raw c snd e = .ok t) :
    ∃ (f : Transaction.TxFields) (qx qy ry : ℕ), Transaction.decodeTx raw = .ok (f, snd) ∧
      Secp256k1.onCurve qx qy = true ∧ Secp256k1.onCurve f.r ry = true ∧ ry % 2 = f.v ∧
      f.r • Secp256k1.affPoint qx qy =
        f.s • Secp256k1.affPoint f.r ry - Transaction.signingHash f • Secp256k1.G ∧
      0 < f.s ∧ f.s < Secp256k1.n ∧
      ((Transaction.signingHash f : ZMod Secp256k1.n) / (f.s : ZMod Secp256k1.n)).val •
          Secp256k1.G +
        ((f.r : ZMod Secp256k1.n) / (f.s : ZMod Secp256k1.n)).val • Secp256k1.affPoint qx qy =
        Secp256k1.affPoint f.r ry ∧
      Secp256k1.address qx qy = snd :=
  Transaction.check_sender_on_curve h

/-! ## Keccak-256 against the vendored FIPS 202 specification -/

theorem keccak256_eq_fips202 (m : List UInt8) :
    Keccak.keccak256 m =
      (Spec.bitsToBytes (ℓ := 32)
        (Spec.SHA3.KECCAK 512 (Spec.bytesToBits (Vector.ofFn fun i : Fin m.length => m[i].toBitVec))
          256)).toList.map UInt8.ofBitVec :=
  CheckerProofs.Fips202.keccak256_eq_spec m

end Checker.Requirements
