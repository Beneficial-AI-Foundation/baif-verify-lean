/-
A primality certificate (Lucas's test, as in a Pratt certificate) that Lean's kernel checks by
running `Checker.modPow`, the package's own modular exponentiation.

To show that `q` is prime, give a witness `a` and the prime factors of `q - 1`: then
`a ^ (q - 1) = 1` modulo `q`, and `a ^ ((q - 1) / r) ≠ 1` modulo `q` for every prime `r` that
divides `q - 1`. The powers are computed by `modPow` (proved equal to `b ^ e % m` in
`Checker.Requirements.modPow_eq`); the argument that this makes `q` prime is Mathlib's
`lucas_primality`.
-/
module

public import CODE.Checker.Arith
public import PROOF.Checker.Requirements
public import PROOF.CheckerProofs.ModPow
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.Data.List.Prime
public import Mathlib.Data.List.Basic

public section

namespace Checker.Primes

/-- Lucas's test, with the powers computed by `modPow`. `fs` lists the prime factors of `q - 1`
with multiplicity (their product is `q - 1`). The first hypothesis is a closed, decidable
statement about numbers: `by decide +kernel` proves it by evaluation. The second one is where the
primality of the factors comes in: `List.Forall Nat.Prime [r₁, r₂, r₃]` unfolds to
`Nat.Prime r₁ ∧ Nat.Prime r₂ ∧ Nat.Prime r₃`, so its proof is the tuple of the factors' theorems. -/
theorem prime_of_certificate {q : ℕ} (a : ℕ) (fs : List ℕ)
    (h : 1 < q ∧ fs.prod = q - 1 ∧ modPow a (q - 1) q = 1 ∧
      ∀ r ∈ fs, modPow a ((q - 1) / r) q ≠ 1)
    (hfs : fs.Forall Nat.Prime) : Nat.Prime q := by
  have hfs : ∀ r ∈ fs, Nat.Prime r := List.forall_iff_forall_mem.mp hfs
  obtain ⟨hq, hprod, h1, hne⟩ := h
  have : NeZero q := ⟨by omega⟩
  have : Fact (1 < q) := ⟨hq⟩
  refine lucas_primality q (a : ZMod q) ?_ ?_
  · rw [← Checker.Requirements.modPow_cast, h1, Nat.cast_one]
  · intro r hr hdvd hpow
    rw [← hprod] at hdvd
    have hmem : r ∈ fs :=
      mem_list_primes_of_dvd_prod hr.prime (fun x hx => (hfs x hx).prime) hdvd
    apply hne r hmem
    rw [Checker.Requirements.modPow_eq_val, hpow, ZMod.val_one]

end Checker.Primes
