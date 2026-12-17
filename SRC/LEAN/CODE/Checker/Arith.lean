/-
Numbers: big-endian bytes to and from `Nat`, and modular exponentiation (signature recovery
will need it for inverses and square roots modulo a prime).

An executable file: the rules are at the top of `Checker/Protocol.lean`.
-/
module

prelude
public import Init.Data.List.Basic
public import Init.Data.UInt.Basic

@[expose] public section

namespace Checker

/-! ## Bytes and numbers -/

/-- A big-endian byte string as a natural number. -/
def natOfBytes (b : List UInt8) : Nat :=
  b.foldl (fun acc x => acc * 256 + x.toNat) 0

/-- The `len` low bytes of `n`, most significant first. -/
def bytesOfNat : (len : Nat) → (n : Nat) → List UInt8
  | 0, _ => []
  | i + 1, n => UInt8.ofNat (n / 256 ^ i) :: bytesOfNat i n

/-! ## Modular exponentiation -/

/-- `acc * b ^ e % m` by squaring and multiplying, from the lowest binary digit of `e` upwards.
Every step halves `e`; `fuel` only has to be at least the number of steps. The recursive call is
the last thing each step does, so the compiled code is a loop and uses no stack. -/
def modPowLoop (m : Nat) : (fuel b e acc : Nat) → Nat
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc
    else modPowLoop m fuel (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

/-- `b ^ e % m`. The exponent itself is the fuel: halving it reaches zero in fewer steps than
that, so the fuel never runs out (`Checker.Requirements.modPow_eq`). -/
def modPow (b e m : Nat) : Nat :=
  modPowLoop m e b e (1 % m)

end Checker
