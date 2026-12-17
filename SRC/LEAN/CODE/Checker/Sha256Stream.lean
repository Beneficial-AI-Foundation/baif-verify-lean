module

prelude
public import Init.Data.List.Basic
public import Init.Data.UInt.Basic
public import Init.Data.ByteArray.Basic
public import CODE.Checker.Sha256

@[expose] public section

namespace Checker

/-- The state of a hash in progress: the hash value after the whole blocks taken so far
(`state`), the bytes given after them (`pending`, fewer than 64 after `init` and `update`), and
the number of bytes given so far (`length`). -/
structure Sha256Stream where
  state : Sha256.State
  pending : List UInt8
  length : Nat

/-- No bytes hashed yet: the initial hash value H(0), nothing pending. -/
def Sha256Stream.init : Sha256Stream := { state := Sha256.init, pending := [], length := 0 }

/-- The bytes of `b` below index `n`, in order, in front of `acc`: `b[0]`, ..., `b[n - 1]`, then
`acc`. Each byte is read with a proof that its index is in range (`ByteArray.get`). The
recursive call is the last thing a step does, so the compiled code is a loop. -/
def Sha256Stream.bytesBelow (b : ByteArray) : Nat → List UInt8 → List UInt8
  | 0, acc => acc
  | n + 1, acc =>
    if h : n < b.size then Sha256Stream.bytesBelow b n (b.get n h :: acc)
    else Sha256Stream.bytesBelow b n acc

/-- The next chunk of the file: its bytes after the pending ones, every whole 64-byte block of
them taken into the hash value (the fuel `m.length / 64` is exact), the rest kept. -/
def Sha256Stream.update (s : Sha256Stream) (chunk : ByteArray) : Sha256Stream :=
  let m := s.pending ++ Sha256Stream.bytesBelow chunk chunk.size []
  let r := Sha256.absorb (m.length / 64) m s.state
  { state := r.1, pending := r.2, length := s.length + chunk.size }

/-- The digest of every chunk given, in order: the pending bytes padded as `sha256` pads the
bytes after its whole blocks (the byte `0x80`, zero bytes up to 56 modulo 64, the length in bits
as 8 bytes), and taken into the hash value. -/
def Sha256Stream.final (s : Sha256Stream) : List UInt8 :=
  let r := s.pending.length
  let pad := 0x80 :: Sha256.zeros (if r < 56 then 55 - r else 119 - r)
  let last := s.pending ++ pad ++ bytesOfNat 8 (8 * s.length)
  Sha256.stateBytes (Sha256.absorb 2 last s.state).1

end Checker
