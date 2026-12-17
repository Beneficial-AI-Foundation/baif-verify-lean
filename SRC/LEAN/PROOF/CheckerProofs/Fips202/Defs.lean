/-
Copyright (c) Microsoft Corporation. All rights reserved.
Licensed under the MIT License (LICENSE.txt, copied from the
upstream repository's LICENSE.txt).

Vendored from microsoft/SymCrypt, branch feature/verifiedcrypto, commit
c2e575ace0ea4b6b7a4184c1f19b81d1d5b2b5be, file SymCRust/lean/Spec/Defs.lean
(SHA-256 52a81c99edb9c035a59a0a5c3ccf0cbb8a83eca2d4ddb246c1d0ad7e75a146ef).

Only the definitions that `CheckerProofs/Fips202/Spec.lean` uses are kept, in the upstream order and
with the upstream text; every other piece is replaced by a line `-- [vendored: upstream lines A-B
omitted: ...]`. Other changes include new imports
(no Aeneas, no Mathlib), the `module` header and `Byte`
defined here as Aeneas defines it, `ℕ` written `Nat`.
-/
module

@[expose] public section

/-!
# Shared Infrastructure

Common definitions and notations used across all algorithm specifications.
Algorithm-specific content lives in its own subdirectory.
-/

namespace Spec

/-- [vendored] Aeneas's `Byte` (Aeneas/Data/Byte.lean: `abbrev Byte := BitVec 8`), which upstream
gets from `import Aeneas`. -/
abbrev Byte := BitVec 8

/-- Rotate a vector at the index level: output[i] = input[(i + n - k) % n].
    Used by FIPS 202 (SHA-3) where index 0 is the least significant bit.
    For big-endian contexts (index 0 = MSB), use `Bits.rotlBE`. -/
def _root_.Vector.rotateLeft (v : Vector α n) (k : Nat) : Vector α n :=
  if h : n = 0 then v
  else Vector.ofFn fun (i : Fin n) => v[(i.val + n - k % n) % n]'(Nat.mod_lt _ (by omega))

-- [vendored: upstream lines 21-23 omitted: `open` of Aeneas's range notations, used only by
-- omitted pieces (the SRRange theorems below and the imperative bitsToBytes_alg3, bytesToBits_alg4)]

namespace Notations

  -- Crypto standards universally write 0 and 1 for boolean values.
  -- These instances let us match that convention in Lean.
  scoped instance : OfNat Bool 0 := ⟨false⟩
  scoped instance : OfNat Bool 1 := ⟨true⟩

  scoped macro_rules
  | `(tactic| get_elem_tactic) => `(tactic| grind)

  -- Standards write X || Y for concatenation; ‖ is the Unicode equivalent.
  -- Vector.append already places the first argument at lower indices,
  -- matching the standard convention.
  scoped infixl:65 " ‖ " => Vector.append

  -- [vendored: upstream lines 40-48 omitted: two theorems about Aeneas's SRRange membership]

end Notations

open Notations

abbrev 𝔹 := Vector Byte

-- [vendored: upstream lines 55-98 omitted: big-endian byte-vector arithmetic, not used by Spec.lean]

/-! ## Bit-Vector Arithmetic

Operations on `Vector Bool n` (bit strings, MSB-first: index 0 = most significant bit)
used by algorithms that operate at the bit level (GF(2^128), SHA-2 words, etc.).
All operations interpret bit 0 as the most significant bit, matching the convention
of NIST SP 800-38D and FIPS 180-4. -/

-- [vendored: upstream lines 106-113 omitted: big-endian Bits.toNatBE and Bits.ofNatBE, not used by
-- Spec.lean]

namespace Notations

  -- [vendored: upstream lines 116-117 omitted: the low-priority big-endian OfNat instance, which
  -- Spec.lean overrides with its own scoped little-endian instance of default priority]

  /-- Bitwise XOR on bit vectors. -/
  scoped instance : HXor (Vector Bool n) (Vector Bool n) (Vector Bool n) :=
    ⟨Vector.zipWith (· != ·)⟩

  /-- Bitwise AND on bit vectors. -/
  scoped instance : HAnd (Vector Bool n) (Vector Bool n) (Vector Bool n) :=
    ⟨Vector.zipWith (· && ·)⟩

  -- [vendored: upstream lines 127-130 omitted: bitwise OR, not used by Spec.lean]

  /-- Bitwise complement on bit vectors. -/
  scoped instance : Complement (Vector Bool n) := ⟨Vector.map (!·)⟩

  -- [vendored: upstream lines 134-141 omitted: big-endian + and >>> on bit vectors, not used by Spec.lean]

end Notations

open Notations

-- [vendored: upstream lines 146-298 omitted: big-endian bit-vector properties and helpers, not
-- used by Spec.lean]

/-! ## General Bit-Vector Helpers

Operations on `Vector Bool n` that are independent of endianness (pure index-level). -/

/-- Zero-extend a bit vector to `m` bits (pad with `false` at higher indices). -/
def Bits.zeroExtend (v : Vector Bool n) (m : Nat) : Vector Bool m :=
  Vector.ofFn fun (i : Fin m) => if h : i.val < n then v[i.val] else false

-- [vendored: upstream line 307 omitted: Bits.rotateLeft, not used by Spec.lean]

/-! ## LSB-First Bit-Vector Operations

Operations on `Vector Bool n` with LSB-first indexing (index 0 = least significant bit).
Used by FIPS 202 (SHA-3), where lane bit z=0 is the LSB.

Note: The `Vector Bool` type itself is index-agnostic. These functions interpret
index 0 as the LSB; the big-endian functions above interpret index 0 as the MSB.
Algorithms should use one convention consistently; SHA-2 uses big-endian (Bits.ofNatBE),
SHA-3 uses little-endian (Bits.ofNatLE). -/

-- [vendored: upstream lines 319-322 omitted: Bits.toNatLE, not used by Spec.lean]

/-- Encode a natural number as a little-endian bit vector (truncates mod 2^n). -/
def Bits.ofNatLE {n : Nat} (val : Nat) : Vector Bool n :=
  Vector.ofFn fun (i : Fin n) => (val >>> i.val) % 2 != 0

/-! ## Byte ↔ Bit Conversions (FIPS 203, Algorithms 3 & 4)

These are defined in the ML-KEM standard but used as shared infrastructure
by multiple algorithms (ML-KEM, FrodoKEM, etc.). -/

/-- Algorithm 3 (FIPS 203): convert a bit vector to a byte vector.
    Pure `Vector.ofFn` version — each byte is accumulated locally. -/
def bitsToBytes {ℓ : Nat} (b : Vector Bool (8 * ℓ)) : 𝔹 ℓ :=
  Vector.ofFn fun ⟨i, _⟩ =>
    Fin.foldl 8 (fun (acc : Byte) (j : Fin 8) =>
      acc + b[8 * i + j.val].toNat * (2 ^ j.val)) 0

-- [vendored: upstream lines 339-345 omitted: bitsToBytes_alg3, written with Aeneas's range notation]

/-- Algorithm 4 (FIPS 203): convert a byte vector to a bit vector.
    Pure `Vector.ofFn` version — each bit is extracted via `Nat.testBit`. -/
def bytesToBits {ℓ : Nat} (B : 𝔹 ℓ) : Vector Bool (8 * ℓ) :=
  Vector.ofFn fun ⟨i, _⟩ => B[i / 8].toNat.testBit (i % 8)

-- [vendored: upstream lines 351-466 omitted: bytesToBits_alg4 (Aeneas's range notation), the
-- byte/bit round-trip theorems (two proved by native_decide, which this package forbids) and the
-- big-endian conversions; none is used by Spec.lean]

/-- Extract `len` elements from `v` starting at offset `off`.
    Works uniformly for `𝔹 n` (byte vectors) and `Vector Bool n` (bit vectors). -/
def slice {n : Nat} (v : Vector α n) (off len : Nat) (h : off + len ≤ n := by grind) : Vector α len :=
  Vector.ofFn fun i => v[off + i]

-- [vendored: upstream lines 472-479 omitted: slices, not used by Spec.lean]

end Spec
