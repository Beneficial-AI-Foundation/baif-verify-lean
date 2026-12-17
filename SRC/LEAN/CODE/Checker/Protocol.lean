module

prelude
public import Init.Data.List.Basic
public import Init.Data.UInt.Basic
public import CODE.Checker.Types
public import CODE.Checker.Sha256

@[expose] public section

namespace Checker

/-! ## Hexadecimal -/

/-- The lowercase hexadecimal digit (ASCII) of a value below 16. -/
def hexDigit (n : UInt8) : UInt8 :=
  if n < 10 then 48 + n else 87 + n

/-- Two lowercase hexadecimal digits per byte, high half first. -/
def hexEncode : List UInt8 → List UInt8
  | [] => []
  | b :: bs => hexDigit (b / 16) :: hexDigit (b % 16) :: hexEncode bs

/-- The value of one lowercase hexadecimal digit: `0`-`9` or `a`-`f`, nothing else. -/
def hexValue (ch : UInt8) : Option UInt8 :=
  if 48 ≤ ch ∧ ch ≤ 57 then some (ch - 48)
  else if 97 ≤ ch ∧ ch ≤ 102 then some (ch - 87)
  else none

/-- Inverse of `hexEncode`: an even number of lowercase hexadecimal digits. -/
def hexDecode : List UInt8 → Option (List UInt8)
  | [] => some []
  | [_] => none
  | h :: l :: rest =>
    match hexValue h, hexValue l, hexDecode rest with
    | some hi, some lo, some bs => some ((hi * 16 + lo) :: bs)
    | _, _, _ => none

/-! ## commitment -/

/-- The domain of the commitment: ASCII `BAIF-TIMESTAMP/commitment/v1` and a zero byte, 29 bytes
(`DOMAIN`, protocol.py:20). -/
def domain : List UInt8 :=
  [66, 65, 73, 70, 45, 84, 73, 77, 69, 83, 84, 65, 77, 80, 47, 99, 111, 109, 109, 105, 116, 109,
   101, 110, 116, 47, 118, 49, 0]

/-- What is hashed: the domain, then the opening, then the digest, as raw bytes
(`DOMAIN + opening + digest`, protocol.py:51). -/
def preimage (opening digest : List UInt8) : List UInt8 :=
  domain ++ opening ++ digest

/-- `commitment` (protocol.py:50-51): the SHA-256 of the preimage. The opening and the digest
must have 32 bytes each (`_raw32`, protocol.py:40-43); otherwise the reason is `encoding`. The
parameters stand in the Python's order: the digest first. -/
def commitment (digest opening : List UInt8) : Except EvidenceReason (List UInt8) :=
  if opening.length = 32 ∧ digest.length = 32 then .ok (sha256 (preimage opening digest))
  else .error .encoding

/-! ## payload and parsePayload -/

/-- ASCII `BAIF-TS:blind:v1:`, 17 bytes (`PAYLOAD_PREFIX`, protocol.py:22). -/
def payloadPrefix : List UInt8 :=
  [66, 65, 73, 70, 45, 84, 83, 58, 98, 108, 105, 110, 100, 58, 118, 49, 58]

/-- `payload` (protocol.py:54-55): the prefix, then the commitment in lowercase hexadecimal, 81
bytes. The commitment must have 32 bytes (`_raw32`); otherwise the reason is `encoding`. -/
def payload (c : List UInt8) : Except EvidenceReason (List UInt8) :=
  if c.length = 32 then .ok (payloadPrefix ++ hexEncode c)
  else .error .encoding

/-- `dropPrefix p b`: what follows `p` in `b`, if `b` starts with `p`. -/
def dropPrefix : List UInt8 → List UInt8 → Option (List UInt8)
  | [], b => some b
  | _ :: _, [] => none
  | p :: ps, x :: xs => if p = x then dropPrefix ps xs else none

/-- `parse_payload` (protocol.py:58-64): the commitment inside an exact payload, which is 81
bytes: the prefix, then 64 lowercase hexadecimal digits. For anything else the reason is
`payload`. -/
def parsePayload (b : List UInt8) : Except EvidenceReason (List UInt8) :=
  if b.length = 81 then
    match dropPrefix payloadPrefix b with
    | some rest =>
      match hexDecode rest with
      | some c => .ok c
      | none => .error .payload
    | none => .error .payload
  else .error .payload

end Checker
