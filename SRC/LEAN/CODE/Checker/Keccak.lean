module

prelude
public import Init.Data.List.Basic
public import Init.Data.UInt.Basic

@[expose] public section

namespace Checker.Keccak

/-- The 25 lanes of the state. -/
structure State where
  a00 : UInt64
  a10 : UInt64
  a20 : UInt64
  a30 : UInt64
  a40 : UInt64
  a01 : UInt64
  a11 : UInt64
  a21 : UInt64
  a31 : UInt64
  a41 : UInt64
  a02 : UInt64
  a12 : UInt64
  a22 : UInt64
  a32 : UInt64
  a42 : UInt64
  a03 : UInt64
  a13 : UInt64
  a23 : UInt64
  a33 : UInt64
  a43 : UInt64
  a04 : UInt64
  a14 : UInt64
  a24 : UInt64
  a34 : UInt64
  a44 : UInt64

/-- The state of all zeros. -/
def zero : State :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- `x` rotated left by `n` bits, for `0 < n < 64`. -/
def rotl (x n : UInt64) : UInt64 := (x <<< n) ||| (x >>> (64 - n))

/-- The 24 round constants (one per round, each added to lane a00). -/
def roundConstants : List UInt64 :=
  [0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
   0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
   0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
   0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
   0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
   0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- One round of Keccak-f[1600] with the round constant `rc`: the steps theta, rho, pi, chi
and iota of the reference. -/
def round (s : State) (rc : UInt64) : State :=
  -- theta: the parity of each column, then for column x the parities of its two neighbours
  -- (the right one rotated by one bit), which are added to every lane of the column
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
  -- rho and pi: lane (x, y), rotated by its offset, becomes lane (y, 2x + 3y)
  let b00 := s.a00 ^^^ d0
  let b02 := rotl (s.a10 ^^^ d1) 1
  let b04 := rotl (s.a20 ^^^ d2) 62
  let b01 := rotl (s.a30 ^^^ d3) 28
  let b03 := rotl (s.a40 ^^^ d4) 27
  let b13 := rotl (s.a01 ^^^ d0) 36
  let b10 := rotl (s.a11 ^^^ d1) 44
  let b12 := rotl (s.a21 ^^^ d2) 6
  let b14 := rotl (s.a31 ^^^ d3) 55
  let b11 := rotl (s.a41 ^^^ d4) 20
  let b21 := rotl (s.a02 ^^^ d0) 3
  let b23 := rotl (s.a12 ^^^ d1) 10
  let b20 := rotl (s.a22 ^^^ d2) 43
  let b22 := rotl (s.a32 ^^^ d3) 25
  let b24 := rotl (s.a42 ^^^ d4) 39
  let b34 := rotl (s.a03 ^^^ d0) 41
  let b31 := rotl (s.a13 ^^^ d1) 45
  let b33 := rotl (s.a23 ^^^ d2) 15
  let b30 := rotl (s.a33 ^^^ d3) 21
  let b32 := rotl (s.a43 ^^^ d4) 8
  let b42 := rotl (s.a04 ^^^ d0) 18
  let b44 := rotl (s.a14 ^^^ d1) 2
  let b41 := rotl (s.a24 ^^^ d2) 61
  let b43 := rotl (s.a34 ^^^ d3) 56
  let b40 := rotl (s.a44 ^^^ d4) 14
  -- chi: each lane with the two lanes to its right in the same row; iota: the constant on a00
  ⟨b00 ^^^ (~~~b10 &&& b20) ^^^ rc,
   b10 ^^^ (~~~b20 &&& b30),
   b20 ^^^ (~~~b30 &&& b40),
   b30 ^^^ (~~~b40 &&& b00),
   b40 ^^^ (~~~b00 &&& b10),
   b01 ^^^ (~~~b11 &&& b21),
   b11 ^^^ (~~~b21 &&& b31),
   b21 ^^^ (~~~b31 &&& b41),
   b31 ^^^ (~~~b41 &&& b01),
   b41 ^^^ (~~~b01 &&& b11),
   b02 ^^^ (~~~b12 &&& b22),
   b12 ^^^ (~~~b22 &&& b32),
   b22 ^^^ (~~~b32 &&& b42),
   b32 ^^^ (~~~b42 &&& b02),
   b42 ^^^ (~~~b02 &&& b12),
   b03 ^^^ (~~~b13 &&& b23),
   b13 ^^^ (~~~b23 &&& b33),
   b23 ^^^ (~~~b33 &&& b43),
   b33 ^^^ (~~~b43 &&& b03),
   b43 ^^^ (~~~b03 &&& b13),
   b04 ^^^ (~~~b14 &&& b24),
   b14 ^^^ (~~~b24 &&& b34),
   b24 ^^^ (~~~b34 &&& b44),
   b34 ^^^ (~~~b44 &&& b04),
   b44 ^^^ (~~~b04 &&& b14)⟩

/-- Keccak-f[1600]: one round per constant in the list. The recursive call is the last thing a
step does, so the compiled code is a loop. -/
def permute : List UInt64 → State → State
  | [], s => s
  | rc :: rcs, s => permute rcs (round s rc)

/-- Eight bytes as a lane, the least significant byte first. -/
def lane (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
    (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)

/-- The eight bytes of a lane, the least significant byte first. -/
def laneBytes (w : UInt64) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
   (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8]

/-- The first `n` lanes of the bytes and what follows them; `none` if fewer than `8 * n` bytes
are left. -/
def takeLanes : (n : Nat) → List UInt8 → Option (List UInt64 × List UInt8)
  | 0, rest => some ([], rest)
  | n + 1, b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    match takeLanes n rest with
    | some (ls, r) => some (lane b0 b1 b2 b3 b4 b5 b6 b7 :: ls, r)
    | none => none
  | _ + 1, _ => none

/-- One block of the input, 17 lanes (136 bytes, the rate), added to the first 17 lanes of the
state. The last 8 lanes (the capacity) never meet the input. Any other number of lanes leaves
the state as it is; `absorb` always gives 17. -/
def addBlock (s : State) : List UInt64 → State
  | [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16] =>
    ⟨s.a00 ^^^ l0, s.a10 ^^^ l1, s.a20 ^^^ l2, s.a30 ^^^ l3, s.a40 ^^^ l4, s.a01 ^^^ l5,
     s.a11 ^^^ l6, s.a21 ^^^ l7, s.a31 ^^^ l8, s.a41 ^^^ l9, s.a02 ^^^ l10, s.a12 ^^^ l11,
     s.a22 ^^^ l12, s.a32 ^^^ l13, s.a42 ^^^ l14, s.a03 ^^^ l15, s.a13 ^^^ l16, s.a23, s.a33, s.a43,
     s.a04, s.a14, s.a24, s.a34, s.a44⟩
  | _ => s

/-- Absorb whole blocks of 136 bytes, at most `fuel` of them; what is left is returned with the
state. The recursive call is the last thing a step does. -/
def absorb : (fuel : Nat) → List UInt8 → State → State × List UInt8
  | 0, m, s => (s, m)
  | fuel + 1, m, s =>
    match takeLanes 17 m with
    | some (ls, rest) => absorb fuel rest (permute roundConstants (addBlock s ls))
    | none => (s, m)

/-- `n` zero bytes. -/
def zeros : Nat → List UInt8
  | 0 => []
  | n + 1 => 0 :: zeros n

/-- The padding after a last part of `r` bytes (`r < 136`), which fills the block: 0x01, zeros
and 0x80, or the one byte 0x81 when a single byte is free. -/
def pad (r : Nat) : List UInt8 :=
  if r = 135 then [0x81] else 0x01 :: (zeros (134 - r) ++ [0x80])

/-- Keccak-256 of a byte string: 32 bytes. -/
def keccak256 (m : List UInt8) : List UInt8 :=
  let (s, last) := absorb (m.length / 136) m zero
  let (s, _) := absorb 1 (last ++ pad last.length) s
  laneBytes s.a00 ++ laneBytes s.a10 ++ laneBytes s.a20 ++ laneBytes s.a30

end Checker.Keccak
