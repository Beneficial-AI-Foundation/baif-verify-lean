/-
Canonical RLP: the items, their encoding, and the strict decoder that accepts exactly the
canonical encoding of one item.

Reference: the pure-Python decoder of rlp 5.0.0 in strict mode, which ethereum.py reaches
through eth-account (`TypedTransaction.from_bytes`, ethereum.py:104): `consume_length_prefix`,
`consume_payload` and `decode` in rlp/codec.py, and the integer sedes in
rlp/sedes/big_endian_int.py. An item is a string of bytes or a list of items. Its encoding:

    a single byte below 0x80           the byte itself
    a string of 0 to 55 bytes          0x80 + length, then the bytes
    a longer string                    0xb7 + n, then the length in n bytes, then the bytes
    a list, its payload 0 to 55 bytes  0xc0 + length, then the payload
    a list with a longer payload       0xf7 + n, then the length in n bytes, then the payload

The payload of a list is the encodings of its items, one after another. A length in n bytes
is big-endian, with no leading zero byte, and n is at most 8. `decode` refuses everything else,
as the strict Python decoder does: a single byte below 0x80 written with a prefix, the long form
for a length below 56, a length with a leading zero byte, an item that runs past the end of
its list or of the input, and any byte after the one item. It also refuses lists nested deeper
than `maxDepth`, where the Python decoder goes on: no input with deeper nesting is a
transaction of the one shape that ethereum.py accepts.

Integers (`natOf`, `natBytes`) are strings: the minimal big-endian bytes, the empty string for
0, never a leading zero byte, and no upper bound (big_endian_int.py:44-53).

Every loop over bytes or over the items of a list is a tail call, which the compiled code
makes a jump. Only the nesting of lists is recursion in the compiled code: `decodeItem` and
`decodeItems` call each other once for each level, at most `maxDepth + 1` levels deep, and
`encode` and `encodeItems` once for each level of the item they are given.

An executable file: the rules are at the top of `Checker/Protocol.lean`.
-/
module

prelude
public import Init.Data.List.Basic
public import Init.Data.UInt.Basic
public import CODE.Checker.Arith

@[expose] public section

namespace Checker.Rlp

/-- An RLP item: a string of bytes, or a list of items. -/
inductive Item where
  | bytes (b : List UInt8)
  | list (items : List Item)

/-- The deepest nesting of lists that `decode` accepts: the transaction's list, its access
list, an entry of the access list, and the entry's list of storage keys. -/
def maxDepth : Nat := 4

/-! ## Integers -/

/-- The bytes of `n` in front of `acc`, most significant first, with no leading zero byte.
Every step divides `n` by 256, so `fuel` only has to be at least `n`. The recursive call is the
last thing a step does, so the compiled code is a loop. -/
def natBytesLoop : (fuel n : Nat) → (acc : List UInt8) → List UInt8
  | 0, _, acc => acc
  | fuel + 1, n, acc => if n = 0 then acc else natBytesLoop fuel (n / 256) (UInt8.ofNat n :: acc)

/-- The minimal big-endian bytes of `n`: the empty string for 0, never a leading zero byte
(`BigEndianInt.serialize`, big_endian_int.py:34-37). -/
def natBytes (n : Nat) : List UInt8 :=
  natBytesLoop n n []

/-- The integer a string stands for: the empty string is 0, and a string that starts with a
zero byte is no integer (big_endian_int.py:44-53: "Invalid serialization (not minimal
length)"). -/
def natOf : List UInt8 → Option Nat
  | [] => some 0
  | b :: bs => if b = 0 then none else some (natOfBytes (b :: bs))

/-! ## Encoding -/

/-- The header of a string (`offset` 128) or of a list (`offset` 192) whose payload has `len`
bytes: one byte below 56, otherwise one byte for the number of bytes of the length, then the
length (`length_prefix`, rlp/codec.py). -/
def lengthPrefix (offset len : Nat) : List UInt8 :=
  if len < 56 then [UInt8.ofNat (offset + len)]
  else
    let lb := natBytes len
    UInt8.ofNat (offset + 55 + lb.length) :: lb

/-- The encoding of a string: a single byte below 0x80 is itself, any other string has a
header. -/
def encodeBytes : List UInt8 → List UInt8
  | [x] => if x.toNat < 128 then [x] else [129, x]
  | s => lengthPrefix 128 s.length ++ s

/-- `pieces`, the last first, joined in order in front of `acc`. A loop. -/
def joinPieces : List (List UInt8) → List UInt8 → List UInt8
  | [], acc => acc
  | p :: ps, acc => joinPieces ps (p ++ acc)

mutual

/-- The encoding of an item. -/
def encode : Item → List UInt8
  | .bytes b => encodeBytes b
  | .list items =>
    let payload := encodeItems items []
    lengthPrefix 192 payload.length ++ payload

/-- The encodings of `items`, one after another, after the encodings in `pieces` (held the last
first). The recursive call over the items is a tail call: a loop. -/
def encodeItems : List Item → List (List UInt8) → List UInt8
  | [], pieces => joinPieces pieces []
  | i :: is, pieces => encodeItems is (encode i :: pieces)

end

/-! ## Decoding -/

/-- `n` bytes taken from the front of `rest` onto `acc`, which holds the bytes taken so far in
reverse order; then those bytes in order, and the bytes after them. `none` if `rest` runs out
first. A loop. -/
def takeBytes : (n : Nat) → (acc rest : List UInt8) → Option (List UInt8 × List UInt8)
  | 0, acc, rest => some (acc.reverse, rest)
  | _ + 1, _, [] => none
  | n + 1, acc, x :: rest => takeBytes n (x :: acc) rest

/-- A length written in `n` bytes at the front of `rest`, and the bytes after it. `none` if the
bytes run out, if the length starts with a zero byte ("Length starts with zero bytes"), or if it
is below 56 ("Long string prefix used for short string", and the same for a list). -/
def readLength (n : Nat) (rest : List UInt8) : Option (Nat × List UInt8) :=
  match takeBytes n [] rest with
  | none => none
  | some (lb, after) =>
    match natOf lb with
    | none => none
    | some len => if len < 56 then none else some (len, after)

/-- The header of an item whose first byte `b0` is 0x80 or above (`consume_length_prefix`,
rlp/codec.py): whether the item is a list, the length of its payload, and the bytes after the
header. -/
def readHead (b0 : UInt8) (rest : List UInt8) : Option (Bool × Nat × List UInt8) :=
  if b0.toNat < 184 then some (false, b0.toNat - 128, rest)
  else if b0.toNat < 192 then
    match readLength (b0.toNat - 183) rest with
    | none => none
    | some (len, after) => some (false, len, after)
  else if b0.toNat < 248 then some (true, b0.toNat - 192, rest)
  else
    match readLength (b0.toNat - 247) rest with
    | none => none
    | some (len, after) => some (true, len, after)

mutual

/-- One item at the front of `b`, and the bytes after it. A list may hold lists nested at most
`depth` deep. Every call reads at least one byte, so `fuel` only has to be at least twice the
number of bytes; `decode` gives that much. -/
def decodeItem : (fuel depth : Nat) → List UInt8 → Option (Item × List UInt8)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | fuel + 1, depth, b0 :: rest =>
    if b0.toNat < 128 then some (.bytes [b0], rest)
    else
      match readHead b0 rest with
      | none => none
      | some (isList, len, body) =>
        match takeBytes len [] body with
        | none => none
        | some (payload, after) =>
          if isList then
            match depth with
            | 0 => none
            | depth + 1 =>
              match decodeItems fuel depth [] payload with
              | none => none
              | some items => some (.list items, after)
          else
            match payload with
            | [x] => if x.toNat < 128 then none else some (.bytes [x], after)
            | _ => some (.bytes payload, after)

/-- The items that make up all of `b`, after the items in `acc` (held the last first): the
payload of a list. `none` if `b` is not a row of whole items. The recursive call over the items
is a tail call: a loop. -/
def decodeItems : (fuel depth : Nat) → (acc : List Item) → List UInt8 → Option (List Item)
  | _, _, acc, [] => some acc.reverse
  | 0, _, _, _ :: _ => none
  | fuel + 1, depth, acc, b =>
    match decodeItem fuel depth b with
    | none => none
    | some (i, rest) => decodeItems fuel depth (i :: acc) rest

end

/-- The one item that `b` is the canonical encoding of, with lists nested at most `maxDepth`
deep; `none` for anything else, a byte after the item included (`rlp.decode` with
`strict=True`, rlp/codec.py). -/
def decode (b : List UInt8) : Option Item :=
  match decodeItem (2 * b.length) maxDepth b with
  | some (t, []) => some t
  | _ => none

end Checker.Rlp
