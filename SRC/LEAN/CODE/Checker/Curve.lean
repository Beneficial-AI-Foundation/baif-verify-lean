/-
Elliptic-curve arithmetic for curves `y² = x³ + b` over the integers modulo a prime `p`, in
Jacobian coordinates: the triple `(X, Y, Z)` with `Z ≠ 0` stands for the affine point
`(X / Z², Y / Z³)`, and a triple with `Z = 0` for the point at infinity. One field inversion is
needed only at the very end (`toAffine`), which is what makes a 256-bit scalar multiplication
affordable in WebAssembly.

The modulus is a parameter, as in `modPow`, so the proofs never have to look inside a 256-bit
literal. The constants of secp256k1 and public-key recovery are in `Checker/Secp256k1.lean`.

An executable file: the rules are at the top of `Checker/Protocol.lean`.
-/
module

prelude
public import Init.Data.List.Basic
public import Init.Data.UInt.Basic
public import CODE.Checker.Arith

@[expose] public section

namespace Checker.Curve

/-! ## The field: numbers modulo `p` -/

/-- `a + b` modulo `p`. -/
def fadd (p a b : Nat) : Nat := (a + b) % p

/-- `a - b` modulo `p`. `p - b % p` never underflows, whatever `a` and `b` are. -/
def fsub (p a b : Nat) : Nat := (a + (p - b % p)) % p

/-- `a * b` modulo `p`. -/
def fmul (p a b : Nat) : Nat := a * b % p

/-- The inverse of `a` modulo a prime `p`, as `a ^ (p - 2)`; zero for `a = 0`. -/
def finv (p a : Nat) : Nat := modPow a (p - 2) p

/-! ## Points in Jacobian coordinates -/

/-- A point in Jacobian coordinates. -/
structure JPoint where
  /-- `X`: the affine `x` is `X / Z²`. -/
  x : Nat
  /-- `Y`: the affine `y` is `Y / Z³`. -/
  y : Nat
  /-- `Z`: zero for the point at infinity. -/
  z : Nat

/-- The point at infinity. (`(1, 1, 0)` satisfies the curve's equation `Y² = X³ + b Z⁶`;
`(0, 1, 0)` does not.) -/
def jinf : JPoint := ⟨1, 1, 0⟩

/-- An affine point `(x, y)` as a Jacobian point. -/
def jofAffine (x y : Nat) : JPoint := ⟨x, y, 1⟩

/-- `P + P`. No case distinction: for `Z = 0` or `Y = 0` the result has `Z = 0`.
With `M = 3X²` and `S = 4XY²`: `X' = M² - 2S`, `Y' = M (S - X') - 8Y⁴`, `Z' = 2YZ`. -/
def jdbl (p : Nat) (P : JPoint) : JPoint :=
  let yy := fmul p P.y P.y
  let s := fmul p 4 (fmul p P.x yy)
  let m := fmul p 3 (fmul p P.x P.x)
  let x' := fsub p (fmul p m m) (fmul p 2 s)
  let y' := fsub p (fmul p m (fsub p s x')) (fmul p 8 (fmul p yy yy))
  ⟨x', y', fmul p 2 (fmul p P.y P.z)⟩

def jadd (p : Nat) (P Q : JPoint) : JPoint :=
  if P.z = 0 then Q
  else if Q.z = 0 then P
  else
    let z1z1 := fmul p P.z P.z
    let z2z2 := fmul p Q.z Q.z
    let u1 := fmul p P.x z2z2
    let u2 := fmul p Q.x z1z1
    let s1 := fmul p P.y (fmul p Q.z z2z2)
    let s2 := fmul p Q.y (fmul p P.z z1z1)
    if u1 = u2 then
      if s1 = s2 then jdbl p P else jinf
    else
      let h := fsub p u2 u1
      let r := fsub p s2 s1
      let hh := fmul p h h
      let hhh := fmul p h hh
      let v := fmul p u1 hh
      let x3 := fsub p (fsub p (fmul p r r) hhh) (fmul p 2 v)
      let y3 := fsub p (fmul p r (fsub p v x3)) (fmul p s1 hhh)
      ⟨x3, y3, fmul p h (fmul p P.z Q.z)⟩

/-- `acc + k • base` by doubling and adding, from the lowest binary digit of `k` upwards. Every
step halves `k`; `fuel` only has to be at least the number of steps. The recursive call is the
last thing each step does, as in `modPowLoop`. -/
def jmulLoop (p : Nat) : (fuel : Nat) → (base : JPoint) → (k : Nat) → (acc : JPoint) → JPoint
  | 0, _, _, acc => acc
  | fuel + 1, base, k, acc =>
    if k = 0 then acc
    else jmulLoop p fuel (jdbl p base) (k / 2) (if k % 2 = 1 then jadd p acc base else acc)

/-- `k • P`. The scalar itself is the fuel, as in `modPow`. -/
def jmul (p k : Nat) (P : JPoint) : JPoint :=
  jmulLoop p k P k jinf

/-- The affine coordinates of a Jacobian point: nothing for the point at infinity. This is the
one field inversion. -/
def toAffine (p : Nat) (P : JPoint) : Option (Nat × Nat) :=
  if P.z = 0 then none
  else
    let zi := finv p P.z
    let zi2 := fmul p zi zi
    some (fmul p P.x zi2, fmul p P.y (fmul p zi zi2))

end Checker.Curve
