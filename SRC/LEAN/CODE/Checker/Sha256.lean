module

prelude
public import Init.Data.List.Basic
public import Init.Data.UInt.Basic
public import CODE.Checker.Arith

@[expose] public section

namespace Checker.Sha256

/-! ## Words (FIPS 180-4, sections 2.2.2, 3.2 and 4.1.2)

A word is a `UInt32`: `+` is addition modulo 2^32, as section 6.2.2 asks. -/

/-- ROTR^n(x) = (x >> n) or (x << 32 - n), for 0 < n < 32 (section 3.2, item 4). -/
def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- Ch(x, y, z) = (x and y) xor (not x and z) (4.2). -/
def ch (x y z : UInt32) : UInt32 := (x &&& y) ^^^ ((~~~x) &&& z)

/-- Maj(x, y, z) = (x and y) xor (x and z) xor (y and z) (4.3). -/
def maj (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- The upper-case sigma 0: ROTR^2(x) xor ROTR^13(x) xor ROTR^22(x) (4.4). -/
def bigSigma0 (x : UInt32) : UInt32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22

/-- The upper-case sigma 1: ROTR^6(x) xor ROTR^11(x) xor ROTR^25(x) (4.5). -/
def bigSigma1 (x : UInt32) : UInt32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25

/-- The lower-case sigma 0: ROTR^7(x) xor ROTR^18(x) xor SHR^3(x) (4.6). -/
def smallSigma0 (x : UInt32) : UInt32 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)

/-- The lower-case sigma 1: ROTR^17(x) xor ROTR^19(x) xor SHR^10(x) (4.7). -/
def smallSigma1 (x : UInt32) : UInt32 := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)

/-! ## Constants (sections 4.2.2 and 5.3.3) -/

/-- K_0 to K_63: the first 32 bits of the fractional parts of the cube roots of the first 64
primes (section 4.2.2). -/
def K : List UInt32 :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
   0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
   0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
   0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
   0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
   0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The eight words of a hash value H_0 to H_7, which are also the working variables a to h. -/
structure State where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

/-- The initial hash value H(0): the first 32 bits of the fractional parts of the square roots
of the first 8 primes (section 5.3.3). -/
def init : State :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

/-! ## One block (section 6.2.2) -/

/-- Step 3 for one `t`, with `k` = K_t and `w` = W_t:
T1 = h + Sigma1(e) + Ch(e, f, g) + K_t + W_t and T2 = Sigma0(a) + Maj(a, b, c); then
h = g, g = f, f = e, e = d + T1, d = c, c = b, b = a, a = T1 + T2. -/
def round (s : State) (k w : UInt32) : State :=
  let t1 := s.h + bigSigma1 s.e + ch s.e s.f s.g + k + w
  let t2 := bigSigma0 s.a + maj s.a s.b s.c
  ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

/-- Steps 1 and 3 together: one round for each constant that is left. The second argument is
the window of sixteen schedule words W_t to W_(t+15), oldest first. A round uses W_t, and the
window moves on by one word: W_(t+16) = sigma1(W_(t+14)) + W_(t+9) + sigma0(W_(t+1)) + W_t,
which is step 1 (W_t = sigma1(W_(t-2)) + W_(t-7) + sigma0(W_(t-15)) + W_(t-16)) with t + 16
for t. The last line answers a window that does not have sixteen words. `absorb` never gives
one (`blockWords 16` returns sixteen words or nothing); the line is there because a function
must answer every list. -/
def rounds : List UInt32 → List UInt32 → State → State
  | [], _, s => s
  | k :: ks, [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15], s =>
    rounds ks
      [w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
       smallSigma1 w14 + w9 + smallSigma0 w1 + w0]
      (round s k w0)
  | _ :: _, _, s => s

/-- The hash value after one more block: `ws` are the sixteen words M_0 to M_15 of the block
(step 1, 0 ≤ t ≤ 15), the working variables start as the hash value before it (step 2), run
through the 64 rounds (step 3), and are added to it word by word (step 4). -/
def compress (s : State) (ws : List UInt32) : State :=
  let t := rounds K ws s
  ⟨s.a + t.a, s.b + t.b, s.c + t.c, s.d + t.d, s.e + t.e, s.f + t.f, s.g + t.g, s.h + t.h⟩

/-! ## Bytes and words (section 3.1, item 2: the most significant byte first) -/

/-- The word of four bytes, the most significant first. -/
def word (b0 b1 b2 b3 : UInt8) : UInt32 :=
  (b0.toUInt32 <<< 24) ||| (b1.toUInt32 <<< 16) ||| (b2.toUInt32 <<< 8) ||| b3.toUInt32

/-- The four bytes of a word, the most significant first. -/
def wordBytes (w : UInt32) : List UInt8 :=
  [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]

/-- The first `n` words of the bytes and the bytes that follow them (section 5.2.1), or `none`
if there are fewer than `4 * n` bytes. -/
def blockWords : (n : Nat) → List UInt8 → Option (List UInt32 × List UInt8)
  | 0, rest => some ([], rest)
  | n + 1, b0 :: b1 :: b2 :: b3 :: rest =>
    match blockWords n rest with
    | some (ws, r) => some (word b0 b1 b2 b3 :: ws, r)
    | none => none
  | _ + 1, _ => none

/-- Take up to `fuel` whole 64-byte blocks from the front of the bytes, in order (the loop
"for i = 1 to N" of section 6.2.2). Returns the hash value and the bytes not taken. It stops
early only when fewer than 64 bytes are left. -/
def absorb : (fuel : Nat) → List UInt8 → State → State × List UInt8
  | 0, m, s => (s, m)
  | fuel + 1, m, s =>
    match blockWords 16 m with
    | some (ws, rest) => absorb fuel rest (compress s ws)
    | none => (s, m)

/-- `n` zero bytes. -/
def zeros : Nat → List UInt8
  | 0 => []
  | n + 1 => 0 :: zeros n

/-- The message digest: H_0 to H_7, each as four bytes (the end of section 6.2.2). -/
def stateBytes (s : State) : List UInt8 :=
  wordBytes s.a ++ wordBytes s.b ++ wordBytes s.c ++ wordBytes s.d ++
    wordBytes s.e ++ wordBytes s.f ++ wordBytes s.g ++ wordBytes s.h

end Checker.Sha256

namespace Checker

/-- The SHA-256 digest of a message of whole bytes: 32 bytes, for a message of any length.

The whole blocks of the message go first (`len / 64` of them, so the fuel is exact). The `r`
bytes that are left, fewer than 64, are padded as section 5.1.1 says: the byte `0x80` (the bit
"1" and seven zero bits), then zero bytes up to 56 modulo 64, then the length of the message in
bits as 8 bytes, the most significant first. That is one more block if `r < 56` and two if not.

A message of 2^61 bytes or more: the standard defines SHA-256 only for messages shorter than
2^64 bits. This function still ends and returns 32 bytes, with the bit length taken modulo 2^64
in the length field (its low 64 bits). That value is not a SHA-256 digest of anything the
standard defines. No such list fits in memory: 2^61 bytes are over two million terabytes. -/
def sha256 (m : List UInt8) : List UInt8 :=
  let len := m.length
  let whole := Sha256.absorb (len / 64) m Sha256.init
  let r := whole.2.length
  let pad := 0x80 :: Sha256.zeros (if r < 56 then 55 - r else 119 - r)
  let last := whole.2 ++ pad ++ bytesOfNat 8 (8 * len)
  Sha256.stateBytes (Sha256.absorb 2 last whole.1).1

end Checker
