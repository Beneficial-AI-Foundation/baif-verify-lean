/-
The fields of a call: how the bytes after the selector are cut into the arguments.

    field = length (4 bytes, big-endian) ‖ that many bytes

The fields must use up the bytes exactly. A length that runs past the end, or fewer than four
bytes where a length must stand, is no list of fields. A field may be empty.

The encoder, `frame`, is in `Checker/FrameLemmas.lean`: the module only reads fields.

An executable file: the rules are at the top of `Checker/Protocol.lean`.
-/
module

prelude
public import Init.Data.List.Basic
public import Init.Data.UInt.Basic
public import CODE.Checker.Arith

@[expose] public section

namespace Checker

/-- A piece of a field: `n` more bytes taken from the front of `rest` onto `acc`, which holds
the bytes taken so far in reverse order; then the piece, put back in order, and the bytes after
it. `none` if `rest` runs out first: that is how a length that runs past the end is found, so
the length of `rest` is never counted. The recursive call is the last thing a step does, so the
compiled code is a loop and uses no stack. -/
def splitField : (n : Nat) → (acc rest : List UInt8) → Option (List UInt8 × List UInt8)
  | 0, acc, rest => some (acc.reverse, rest)
  | _ + 1, _, [] => none
  | n + 1, acc, x :: rest => splitField n (x :: acc) rest

/-- The pieces `ps`, the last piece first, joined in order in front of `acc`. A loop: `++` is
compiled to `List.appendTR` (a `csimp` of `Init.Data.List.Basic`). -/
def joinPieces : List (List UInt8) → List UInt8 → List UInt8
  | [], acc => acc
  | p :: ps, acc => joinPieces ps (p ++ acc)

def takeField : (fuel n : Nat) → (pieces : List (List UInt8)) → List UInt8 →
    Option (List UInt8 × List UInt8)
  | _, 0, pieces, rest => some (joinPieces pieces [], rest)
  | 0, _ + 1, _, _ => none
  | fuel + 1, n + 1, pieces, rest =>
    let size := if n + 1 ≤ 256 then n + 1 else 256
    match splitField size [] rest with
    | some (piece, after) => takeField fuel (n + 1 - size) (piece :: pieces) after
    | none => none

/-- The fields in `b` after the fields in `acc` (held in reverse order), or `none` if `b` is not
a row of whole fields. Every field takes at least its four bytes of length, so `fuel` only has
to be at least the number of fields. The recursive call is the last thing a step does, so the
compiled code is a loop and uses no stack. -/
def parseFields : (fuel : Nat) → (acc : List (List UInt8)) → List UInt8 → Option (List (List UInt8))
  | _, acc, [] => some acc.reverse
  | 0, _, _ :: _ => none
  | fuel + 1, acc, b0 :: b1 :: b2 :: b3 :: rest =>
    let n := natOfBytes [b0, b1, b2, b3]
    match takeField n n [] rest with
    | some (field, after) => parseFields fuel (field :: acc) after
    | none => none
  | _ + 1, _, _ => none

/-- The fields in `b`. The length of `b` is fuel enough: it is at least the number of fields. -/
def unframe (b : List UInt8) : Option (List (List UInt8)) :=
  parseFields b.length [] b

end Checker
