/-
The one function the WebAssembly module offers: bytes in, bytes out (format 1).

The input is a selector byte, then the fields (`Checker/Frame.lean`: each field is its length
as 4 big-endian bytes, then that many bytes; the fields use up the input exactly):

  1  payload             commitment
  2  parsePayload        data
  3  modPow              base, exponent, modulus: 32 bytes each, big-endian; the modulus not zero
  4  commitment          digest, opening
  5  sha256              message
  6  kindMatchesContent  kind (a `PackageKind` name), hasTransaction, hasInclusion, hasFinality
  7  outcome             documentKind (empty for no document, else an `InputKind` name),
                         digestMatches (empty exactly when documentKind is empty),
                         commitmentMatched, status (a `ChainStatus` name), finality (a `Finality`
                         name), evidenceReady
  8  keccak256           message
  9  recover             r, s, z: 32 bytes each, big-endian; v: one byte, any value
 10  decode              raw
 11  check               raw, chainId (a number), sender (20 bytes), hasExpected (a flag),
                         expected (empty when hasExpected is 0)
 12  calldataGas         data
 13  replay              a whole run of the command, for the tests (`Checker/Replay.lean`): the
                         clock, the arguments, the files and curl's output for each question;
                         the answer is status 0 and the run's ending and actions, or `[1]` for
                         fields that are no script (`Replay.scriptOf` is `none`)

A flag is a field of one byte, 0 for false or 1 for true. A name is a field that holds the ASCII
name of a value (`Checker/Types.lean`). A number is its minimal big-endian bytes: the empty field
is 0, and a field that starts with a zero byte is no number (`Rlp.natOf`).

The first byte of the answer is the status:
  0  success; the result follows. Selector 8: the 32 bytes of `Keccak.keccak256`.
     `Checker.Requirements.keccak256_eq_fips202` proves this Lean function agrees with
     Keccak-256 in the vendored FIPS 202 specification.
     Selector 9: nothing more when `Secp256k1.recover` gives nothing;
     otherwise the key's x and y, 32 bytes each, big-endian, then its address (20 bytes,
     `Secp256k1.address`, which hashes with `Keccak.keccak256`). Selector 10: the fields
     chainId, nonce, maxPriorityFeePerGas, maxFeePerGas, gas, to, value, data, accessList (its
     RLP encoding), v, r, s and the sender's address (20 bytes), written as the input's fields
     are, numbers as their minimal big-endian bytes. Selector 11: the fields hash, chainId,
     sender, nonce, gasLimit, maxFeePerGas, maxPriorityFeePerGas and data of the checked
     transaction, written in the same way. Selector 12: the gas as 8 big-endian bytes;
  1  the call is malformed; nothing follows. That is: an empty input, an input longer than
     `maxInput`, bytes that are not a row of whole fields, an unknown selector, a number of
     fields that is not the selector's, a field that must be a flag or a name and is neither,
     for selector 3 a field that is not 32 bytes or a modulus of zero, for selector 9 a field
     of r, s or z that is not 32 bytes or a field of v that is not one byte, and for selector 11
     a chainId that is no number, a sender that is not 20 bytes, an expected field that is not
     empty when hasExpected is 0, and a transaction that `Transaction.check` refuses with no
     reason (`TxRefusal.noReason`: the Python raises a plain `ValueError` there, with no reason
     code);
  2  the function refuses its argument with a reason of the Python reference; the reason's
     ASCII name follows: `EvidenceReason.name` for selectors 1, 2 and 4, `TxReason.name` for
     selectors 10 and 11.

Every check that leads to a status is in this file and in the functions it calls, not in the C
or the JavaScript around this code. `call` compares the size of the input with `maxInput`
before it turns the bytes into a list.

An executable file: the rules are at the top of `Checker/Protocol.lean`.
-/
module

prelude
public import Init.Data.ByteArray.Basic
public import CODE.Checker.Types
public import CODE.Checker.Arith
public import CODE.Checker.Sha256
public import CODE.Checker.Protocol
public import CODE.Checker.Outcome
public import CODE.Checker.Frame
public import CODE.Checker.Keccak
public import CODE.Checker.Curve
public import CODE.Checker.Secp256k1
public import CODE.Checker.Rlp
public import CODE.Checker.Transaction
public import CODE.Checker.Replay

@[expose] public section

namespace Checker

/-- The longest input that `call` looks at, in bytes. -/
def maxInput : Nat := 65536

/-- A flag: a field of exactly one byte, 0 for false or 1 for true. -/
def flag : List UInt8 → Option Bool
  | [0] => some false
  | [1] => some true
  | _ => none

/-- The answer for a result of `commitment`, `payload` or `parsePayload`: status 0 and the
result, or status 2 and the name of the reason. -/
def reply : Except EvidenceReason (List UInt8) → List UInt8
  | .ok result => 0 :: result
  | .error reason => 2 :: reason.name

/-- The first two fields of selector 7: both empty for no document; otherwise the name of an
`InputKind` and a flag. Anything else is malformed (`none`). -/
def documentOf (documentKind digestMatches : List UInt8) : Option (Option DocumentResult) :=
  match documentKind, digestMatches with
  | [], [] => some none
  | [], _ :: _ => none
  | _ :: _, _ =>
    match InputKind.parse documentKind, flag digestMatches with
    | some inputKind, some digestMatches => some (some { inputKind, digestMatches })
    | _, _ => none

/-- The four bytes of a field's length, the most significant first, as `Checker/Frame.lean`
reads them: the length modulo 2^32. -/
def lengthBytes (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n / 16777216), UInt8.ofNat (n / 65536), UInt8.ofNat (n / 256), UInt8.ofNat n]

/-- The fields `fs` written as bytes after the pieces in `pieces` (held the last first): for each
field its length in four bytes, then the field. The recursive call is the last thing a step does,
so the compiled code is a loop. -/
def writeFieldsLoop : List (List UInt8) → List (List UInt8) → List UInt8
  | [], pieces => joinPieces pieces []
  | f :: fs, pieces => writeFieldsLoop fs (f :: lengthBytes f.length :: pieces)

/-- The fields as bytes, in the form in which `Checker/Frame.lean` reads the input's fields: the
results of selectors 10 and 11. -/
def writeFields (fields : List (List UInt8)) : List UInt8 :=
  writeFieldsLoop fields []

/-- Selector 9: `Secp256k1.recover` on `r`, `s`, `z` (32 big-endian bytes each) and the byte of
`v`. Nothing after the status when it gives nothing; otherwise the key's coordinates (32 bytes
each) and its address. -/
def answerRecover (r s z v : List UInt8) : List UInt8 :=
  match v with
  | [vb] =>
    if r.length = 32 ∧ s.length = 32 ∧ z.length = 32 then
      match Secp256k1.recover (natOfBytes r) (natOfBytes s) vb.toNat (natOfBytes z) with
      | none => [0]
      | some (qx, qy) => 0 :: (bytesOfNat 32 qx ++ bytesOfNat 32 qy ++ Secp256k1.address qx qy)
    else [1]
  | _ => [1]

/-- Selector 10: `Transaction.decodeTx`. Its 12 fields and the sender's address, or the name of
the reason. -/
def answerDecode (raw : List UInt8) : List UInt8 :=
  match Transaction.decodeTx raw with
  | .error r => 2 :: r.name
  | .ok (f, sender) =>
    0 :: writeFields [Rlp.natBytes f.chainId, Rlp.natBytes f.nonce,
      Rlp.natBytes f.maxPriorityFeePerGas, Rlp.natBytes f.maxFeePerGas, Rlp.natBytes f.gas, f.to,
      Rlp.natBytes f.value, f.data, Rlp.encode (Transaction.accessListItem f.accessList),
      Rlp.natBytes f.v, Rlp.natBytes f.r, Rlp.natBytes f.s, sender]

/-- The expected payload of selector 11, from its flag and its last field: none when the flag is
false and the field empty, the field when the flag is true. A flag that is false with a field
that is not empty is malformed (`none`): "no expected payload" and "the empty payload is expected"
are different calls of the Python's `check` (`expected_payload=None` and `b""`). -/
def expectedOf : Bool → List UInt8 → Option (Option (List UInt8))
  | false, [] => some none
  | false, _ :: _ => none
  | true, e => some (some e)

/-- Selector 11: `Transaction.check` on `raw`, the chain id (a number), the sender (20 bytes) and
the expected payload. The checked transaction's hash and intent, or the name of the reason; `[1]`
for a malformed field, and where `check` refuses with no reason (`TxRefusal.noReason`). -/
def answerCheck (raw chainId sender hasExpected expected : List UInt8) : List UInt8 :=
  match Rlp.natOf chainId, flag hasExpected with
  | some c, some h =>
    if sender.length = 20 then
      match expectedOf h expected with
      | none => [1]
      | some e =>
        match Transaction.check raw c sender e with
        | .ok t =>
          0 :: writeFields [t.hash, Rlp.natBytes t.intent.chainId, t.intent.sender,
            Rlp.natBytes t.intent.nonce, Rlp.natBytes t.intent.gasLimit,
            Rlp.natBytes t.intent.maxFeePerGas, Rlp.natBytes t.intent.maxPriorityFeePerGas,
            t.intent.data]
        | .error (.reason r) => 2 :: r.name
        | .error .noReason => [1]
    else [1]
  | _, _ => [1]

/-- The answer to a call with this selector and these fields. -/
def answer : UInt8 → List (List UInt8) → List UInt8
  | 1, [c] => reply (payload c)
  | 2, [data] => reply (parsePayload data)
  | 3, [base, exponent, modulus] =>
    if base.length = 32 ∧ exponent.length = 32 ∧ modulus.length = 32 then
      if natOfBytes modulus = 0 then [1]
      else 0 :: bytesOfNat 32 (modPow (natOfBytes base) (natOfBytes exponent) (natOfBytes modulus))
    else [1]
  | 4, [digest, opening] => reply (commitment digest opening)
  | 5, [message] => 0 :: sha256 message
  | 6, [kind, hasTransaction, hasInclusion, hasFinality] =>
    match PackageKind.parse kind, flag hasTransaction, flag hasInclusion, flag hasFinality with
    | some kind, some t, some i, some f => [0, if kindMatchesContent kind t i f then 1 else 0]
    | _, _, _, _ => [1]
  | 7, [documentKind, digestMatches, commitmentMatched, status, finality, evidenceReady] =>
    match documentOf documentKind digestMatches, flag commitmentMatched, ChainStatus.parse status,
      Finality.parse finality, flag evidenceReady with
    | some document, some matched, some status, some finality, some evidenceReady =>
      0 :: (outcome { document, commitment := { matched }, chain := { status, finality },
                      evidenceReady }).name
    | _, _, _, _, _ => [1]
  | 8, [message] => 0 :: Keccak.keccak256 message
  | 9, [r, s, z, v] => answerRecover r s z v
  | 10, [raw] => answerDecode raw
  | 11, [raw, chainId, sender, hasExpected, expected] =>
    answerCheck raw chainId sender hasExpected expected
  | 12, [data] => 0 :: bytesOfNat 8 (Transaction.calldataGas data)
  | 13, fields => Replay.answer fields
  | _, _ => [1]

/-- The answer to one call: the bytes after the selector are cut into fields, once, and the
selector and the fields decide the answer. -/
def dispatch : List UInt8 → List UInt8
  | [] => [1]
  | selector :: rest =>
    match unframe rest with
    | some fields => answer selector fields
    | none => [1]

@[export baif_lean_call]
def call (input : ByteArray) : ByteArray :=
  if input.size ≤ maxInput then ByteArray.mk (dispatch input.data.toList).toArray
  else ByteArray.mk [1].toArray

end Checker
