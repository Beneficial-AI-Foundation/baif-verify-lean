/-
Trial (14 Dec 2026): `Checker.Keccak.round` split into its four steps on our own lanes
(`thetaL`, `rhoPiL`, `chiL`, `iotaL`); `round_eq_steps`, by `rfl`, says the split is the same terms.
Core Lean only: no Mathlib.
-/
module

public import PROOF.CheckerProofs.Fips202.Lane

@[expose] public section

namespace CheckerProofs.Fips202

open Spec.SHA3
open scoped Spec.Notations
open Checker.Keccak (rotl round roundConstants)

/-- θ on our lanes: the column parities `c`, their combinations `d`, added to every lane. -/
def thetaL (s : Checker.Keccak.State) : Checker.Keccak.State :=
  let c0 := s.a00 ^^^ s.a01 ^^^ s.a02 ^^^ s.a03 ^^^ s.a04
  let c1 := s.a10 ^^^ s.a11 ^^^ s.a12 ^^^ s.a13 ^^^ s.a14
  let c2 := s.a20 ^^^ s.a21 ^^^ s.a22 ^^^ s.a23 ^^^ s.a24
  let c3 := s.a30 ^^^ s.a31 ^^^ s.a32 ^^^ s.a33 ^^^ s.a34
  let c4 := s.a40 ^^^ s.a41 ^^^ s.a42 ^^^ s.a43 ^^^ s.a44
  let d0 := c4 ^^^ rotl c1 1
  let d1 := c0 ^^^ rotl c2 1
  let d2 := c1 ^^^ rotl c3 1
  let d3 := c2 ^^^ rotl c4 1
  let d4 := c3 ^^^ rotl c0 1
  ⟨s.a00 ^^^ d0, s.a10 ^^^ d1, s.a20 ^^^ d2, s.a30 ^^^ d3, s.a40 ^^^ d4,
   s.a01 ^^^ d0, s.a11 ^^^ d1, s.a21 ^^^ d2, s.a31 ^^^ d3, s.a41 ^^^ d4,
   s.a02 ^^^ d0, s.a12 ^^^ d1, s.a22 ^^^ d2, s.a32 ^^^ d3, s.a42 ^^^ d4,
   s.a03 ^^^ d0, s.a13 ^^^ d1, s.a23 ^^^ d2, s.a33 ^^^ d3, s.a43 ^^^ d4,
   s.a04 ^^^ d0, s.a14 ^^^ d1, s.a24 ^^^ d2, s.a34 ^^^ d3, s.a44 ^^^ d4⟩

/-- ρ then π on our lanes: lane `(x, y)`, rotated by its offset, becomes lane `(y, 2x + 3y)`. -/
def rhoPiL (s : Checker.Keccak.State) : Checker.Keccak.State :=
  let b00 := s.a00
  let b02 := rotl s.a10 1
  let b04 := rotl s.a20 62
  let b01 := rotl s.a30 28
  let b03 := rotl s.a40 27
  let b13 := rotl s.a01 36
  let b10 := rotl s.a11 44
  let b12 := rotl s.a21 6
  let b14 := rotl s.a31 55
  let b11 := rotl s.a41 20
  let b21 := rotl s.a02 3
  let b23 := rotl s.a12 10
  let b20 := rotl s.a22 43
  let b22 := rotl s.a32 25
  let b24 := rotl s.a42 39
  let b34 := rotl s.a03 41
  let b31 := rotl s.a13 45
  let b33 := rotl s.a23 15
  let b30 := rotl s.a33 21
  let b32 := rotl s.a43 8
  let b42 := rotl s.a04 18
  let b44 := rotl s.a14 2
  let b41 := rotl s.a24 61
  let b43 := rotl s.a34 56
  let b40 := rotl s.a44 14
  ⟨b00, b10, b20, b30, b40, b01, b11, b21, b31, b41, b02, b12, b22, b32, b42,
   b03, b13, b23, b33, b43, b04, b14, b24, b34, b44⟩

/-- χ on our lanes: each lane with the two to its right in its row. -/
def chiL (s : Checker.Keccak.State) : Checker.Keccak.State :=
  ⟨s.a00 ^^^ (~~~s.a10 &&& s.a20), s.a10 ^^^ (~~~s.a20 &&& s.a30), s.a20 ^^^ (~~~s.a30 &&& s.a40),
   s.a30 ^^^ (~~~s.a40 &&& s.a00), s.a40 ^^^ (~~~s.a00 &&& s.a10),
   s.a01 ^^^ (~~~s.a11 &&& s.a21), s.a11 ^^^ (~~~s.a21 &&& s.a31), s.a21 ^^^ (~~~s.a31 &&& s.a41),
   s.a31 ^^^ (~~~s.a41 &&& s.a01), s.a41 ^^^ (~~~s.a01 &&& s.a11),
   s.a02 ^^^ (~~~s.a12 &&& s.a22), s.a12 ^^^ (~~~s.a22 &&& s.a32), s.a22 ^^^ (~~~s.a32 &&& s.a42),
   s.a32 ^^^ (~~~s.a42 &&& s.a02), s.a42 ^^^ (~~~s.a02 &&& s.a12),
   s.a03 ^^^ (~~~s.a13 &&& s.a23), s.a13 ^^^ (~~~s.a23 &&& s.a33), s.a23 ^^^ (~~~s.a33 &&& s.a43),
   s.a33 ^^^ (~~~s.a43 &&& s.a03), s.a43 ^^^ (~~~s.a03 &&& s.a13),
   s.a04 ^^^ (~~~s.a14 &&& s.a24), s.a14 ^^^ (~~~s.a24 &&& s.a34), s.a24 ^^^ (~~~s.a34 &&& s.a44),
   s.a34 ^^^ (~~~s.a44 &&& s.a04), s.a44 ^^^ (~~~s.a04 &&& s.a14)⟩

/-- ι on our lanes: the round constant added to lane `(0, 0)`. -/
def iotaL (s : Checker.Keccak.State) (rc : UInt64) : Checker.Keccak.State := { s with a00 := s.a00 ^^^ rc }

/-- `round` is the four steps in order: the same terms, split. -/
theorem round_eq_steps (s : Checker.Keccak.State) (rc : UInt64) :
    round s rc = iotaL (chiL (rhoPiL (thetaL s))) rc := rfl

end CheckerProofs.Fips202
