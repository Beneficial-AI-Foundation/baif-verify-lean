/-
secp256k1, the curve of Ethereum's signatures: its constants, the curve point with a given `x`
(`liftX`), public-key recovery from a signature (`recover`) and the address of a public key
(`address`). The arithmetic of points is in `Checker/Curve.lean`, Keccak-256 in
`Checker/Keccak.lean`.

An executable file: the rules are at the top of `Checker/Protocol.lean`.
-/
module

prelude
public import Init.Data.List.Basic
public import Init.Data.UInt.Basic
public import CODE.Checker.Arith
public import CODE.Checker.Curve
public import CODE.Checker.Keccak

@[expose] public section

namespace Checker.Secp256k1

open Checker.Curve

/-- The field's prime, `2²⁵⁶ - 2³² - 977`. -/
def p : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

/-- The order of the generator (a prime). -/
def n : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

/-- The curve is `y² = x³ + 7`. -/
def b : Nat := 7

/-- The generator's `x`. -/
def gx : Nat := 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798

/-- The generator's `y`. -/
def gy : Nat := 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

/-- The generator. -/
def g : JPoint := jofAffine gx gy

/-- Whether `(x, y)` is a point of the curve with both coordinates below `p`. -/
def onCurve (x y : Nat) : Bool :=
  x < p && y < p && fmul p y y == fadd p (fmul p x (fmul p x x)) b

/-- The curve point with the given `x` whose `y` has the given parity (`odd = 0` or `1`), if
there is one. `p % 4 = 3`, so the only candidates for a square root of `c` are `± c ^ ((p+1)/4)`;
the candidate is checked, because for half of all `x` there is no root. -/
def liftX (x odd : Nat) : Option (Nat × Nat) :=
  if x < p then
    let c := fadd p (fmul p x (fmul p x x)) b
    let y := modPow c ((p + 1) / 4) p
    if fmul p y y = c then
      let y' := if y % 2 = odd then y else fsub p 0 y
      if y' % 2 = odd then some (x, y') else none
    else none
  else none

/-- Public-key recovery: from a signature `(r, s)` with recovery bit `v` on the message hash `z`,
the public key `Q = r⁻¹ (s R - z G)`, where `R` is the curve point with `x = r` and `y` of parity
`v`. Computed as `u1 • G + u2 • R` with `u1 = -z r⁻¹` and `u2 = s r⁻¹` modulo `n`. Nothing if the
numbers are out of range, if there is no such `R`, or if the result is the point at infinity.

Reducing the scalars modulo `n` is right for `R` as it is for `G`, because `n` kills every point
of the curve: the curve has exactly `n` points. Only `x = r` is tried, never `x = r + n`, as in
`ecdsa_raw_recover` of eth-keys 0.8.0 (eth_keys/backends/native/ecdsa.py:168-195), which
ethereum.py reaches through `Account.recover_transaction` (line 113). -/
def recover (r s v z : Nat) : Option (Nat × Nat) :=
  if 0 < r ∧ r < n ∧ 0 < s ∧ s < n ∧ v < 2 then
    match liftX r v with
    | none => none
    | some (x, y) =>
      let rinv := finv n r
      let u1 := fmul n (fsub n 0 z) rinv
      let u2 := fmul n s rinv
      toAffine p (jadd p (jmul p u1 g) (jmul p u2 (jofAffine x y)))
  else none

/-- The Ethereum address of the public key `(qx, qy)`: the Keccak-256 (by `Keccak.keccak256`,
which is Keccak-256 by test) of the key's 64 bytes, `qx` then `qy`, 32 big-endian bytes each,
without its first 12 bytes: the last 20 of its 32. Reference: `public_key_bytes_to_address` of
eth-keys 0.8.0 (eth_keys/utils/address.py:6-7, `keccak(public_key_bytes)[-20:]`), on the 64
bytes that `ecdsa_raw_recover` returns. The first 12 bytes are matched off one by one, so no
`List.drop` is called. -/
def address (qx qy : Nat) : List UInt8 :=
  match Keccak.keccak256 (bytesOfNat 32 qx ++ bytesOfNat 32 qy) with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest => rest
  | _ => []

end Checker.Secp256k1
