/-
Requirement 6 in Mathlib's group: what `decodeTx` and `check` (Checker/Transaction.lean) accept,
read on the curve.

`decodeTx` returns a sender only when `Secp256k1.recover` answers a pair `(qx, qy)` for `r`, `s`,
`v` and the signing hash (`decodeTx_ok`, Checker/TransactionLemmas.lean), and `check` accepts only
what `decodeTx` accepts with the expected sender (`check_ok`, the same file). With the recovery
theorems of `CheckerProofs/Secp256k1Recover.lean` (`recover_sound`, `recover_verifies`) this file
proves, about those Lean functions:

  * `decodeTx_sender_on_curve` (R6.5): the sender that `decodeTx` returns is the address of a
    point `Q = (qx, qy)` of the curve, and there is a point `R = (r, ry)` of the curve with `ry` of
    parity `v`, such that `r • Q = s • R - z • G` and `(z / s) • G + (r / s) • Q = R` in Mathlib's
    group, with `z` the signing hash and the two divisions made in `ZMod n`;
  * `check_sender_on_curve` (R6.2): the same for what `check` accepts, with the expected sender,
    whether an expected payload is given or not.

The scalars `z / s` and `r / s` are elements of `ZMod n`; they act on a point as their
representative in `0 .. n - 1` (`ZMod.val`), by the `•` of whole numbers. (Read from Mathlib's
source, not proved here: Mathlib's own `ZMod n`-module structure on a group killed by `n`,
`AddCommMonoid.zmodModule` in Mathlib/Algebra/Module/ZMod.lean, acts the same way.)
`fmul_finv_eq_val_div` says that this representative is the number `fmul n a (finv n s)` of the
code's arithmetic, the scalars of `recover_verifies`.

`signingHash` and `Secp256k1.address` use `Keccak.keccak256`, which is the Keccak-256 of the
vendored FIPS 202 specification (MK1). The requirements are in `CheckerProofs/Requirements.lean`;
requirement 6 is R6.2 read together with R6.1 and R6.1b of Checker/Requirements.lean.

A proof file of the Mathlib package: never linked into the WebAssembly module.
-/
module

public import PROOF.CheckerProofs.Secp256k1Recover
public import PROOF.Checker.TransactionLemmas

public section

namespace Checker.Transaction

/-- For `0 < s < n`, the representative in `0 .. n - 1` of `a / s` computed in `ZMod n` is the
number `fmul n a (finv n s)` that the code's arithmetic gives. -/
theorem fmul_finv_eq_val_div (a : ℕ) {s : ℕ} (hs0 : 0 < s) (hsn : s < Secp256k1.n) :
    Curve.fmul Secp256k1.n a (Curve.finv Secp256k1.n s) =
      ((a : ZMod Secp256k1.n) / (s : ZMod Secp256k1.n)).val := by
  have hs : (s : ZMod Secp256k1.n) ≠ 0 := Curve.cast_ne_zero hsn (Nat.pos_iff_ne_zero.mp hs0)
  have h1 : ((Curve.fmul Secp256k1.n a (Curve.finv Secp256k1.n s) : ℕ) : ZMod Secp256k1.n) =
      (a : ZMod Secp256k1.n) / (s : ZMod Secp256k1.n) := by
    rw [Curve.cast_fmul, Curve.cast_finv hs]
    exact (div_eq_mul_inv _ _).symm
  rw [← h1, ZMod.val_natCast_of_lt (Curve.fmul_lt Secp256k1.n_pos _ _)]

/-- **R6.5** (the requirement is in `CheckerProofs/Requirements.lean`). If `decodeTx` accepts
`raw` with fields `f` and the address `a`, there are `qx`, `qy`, `ry` such that `(qx, qy)` and
`(f.r, ry)` pass `onCurve`, `ry % 2 = f.v`, `f.r • Q = f.s • R - z • G`, `0 < f.s < n`,
`(z / f.s) • G + (f.r / f.s) • Q = R` with the divisions in `ZMod n`, and `address qx qy = a`;
`Q = affPoint qx qy`, `R = affPoint f.r ry`, `z = signingHash f`. -/
theorem decodeTx_sender_on_curve {raw : List UInt8} {f : TxFields} {a : List UInt8}
    (h : decodeTx raw = .ok (f, a)) :
    ∃ qx qy ry : ℕ,
      Secp256k1.onCurve qx qy = true ∧ Secp256k1.onCurve f.r ry = true ∧ ry % 2 = f.v ∧
      f.r • Secp256k1.affPoint qx qy =
        f.s • Secp256k1.affPoint f.r ry - signingHash f • Secp256k1.G ∧
      0 < f.s ∧ f.s < Secp256k1.n ∧
      ((signingHash f : ZMod Secp256k1.n) / (f.s : ZMod Secp256k1.n)).val • Secp256k1.G +
          ((f.r : ZMod Secp256k1.n) / (f.s : ZMod Secp256k1.n)).val • Secp256k1.affPoint qx qy =
        Secp256k1.affPoint f.r ry ∧
      Secp256k1.address qx qy = a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, qx, qy, hrec, haddr⟩ := decodeTx_ok h
  obtain ⟨ry, hpar, hon, hQ, heq⟩ := Secp256k1.recover_sound hrec
  obtain ⟨ry', hpar', hon', _, hver⟩ := Secp256k1.recover_verifies hrec
  have hry : ry' = ry := Secp256k1.y_unique hon' hon (hpar'.trans hpar.symm)
  rw [hry] at hver
  obtain ⟨_, _, _, ⟨_, _, hs0, hsn, _⟩, _, _⟩ := Secp256k1.recover_raw hrec
  rw [fmul_finv_eq_val_div _ hs0 hsn, fmul_finv_eq_val_div _ hs0 hsn] at hver
  exact ⟨qx, qy, ry, hQ, hon, hpar, heq, hs0, hsn, hver, haddr⟩

/-- **R6.2** (the requirement is in `CheckerProofs/Requirements.lean`). If `check` accepts `raw`
for the chain id `c`, the sender `snd` and the expected payload `e` (given or not), then
`decodeTx` accepts `raw` with fields `f` and the sender `snd`, and the conclusion of
`decodeTx_sender_on_curve` holds with `a = snd`. -/
theorem check_sender_on_curve {raw : List UInt8} {c : ℕ} {snd : List UInt8}
    {e : Option (List UInt8)} {t : Checked} (h : check raw c snd e = .ok t) :
    ∃ (f : TxFields) (qx qy ry : ℕ), decodeTx raw = .ok (f, snd) ∧
      Secp256k1.onCurve qx qy = true ∧ Secp256k1.onCurve f.r ry = true ∧ ry % 2 = f.v ∧
      f.r • Secp256k1.affPoint qx qy =
        f.s • Secp256k1.affPoint f.r ry - signingHash f • Secp256k1.G ∧
      0 < f.s ∧ f.s < Secp256k1.n ∧
      ((signingHash f : ZMod Secp256k1.n) / (f.s : ZMod Secp256k1.n)).val • Secp256k1.G +
          ((f.r : ZMod Secp256k1.n) / (f.s : ZMod Secp256k1.n)).val • Secp256k1.affPoint qx qy =
        Secp256k1.affPoint f.r ry ∧
      Secp256k1.address qx qy = snd := by
  obtain ⟨f, hdec, _⟩ := check_ok h
  obtain ⟨qx, qy, ry, hrest⟩ := decodeTx_sender_on_curve hdec
  exact ⟨f, qx, qy, ry, hdec, hrest⟩

end Checker.Transaction
