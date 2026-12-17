module

prelude
public import Init.Data.List.Basic
public import Init.Data.UInt.Basic

@[expose] public section

namespace Checker

/-- The first value in `all` whose name is exactly `b`. -/
def ofName {α : Type} (name : α → List UInt8) : List α → List UInt8 → Option α
  | [], _ => none
  | x :: xs, b => if name x = b then some x else ofName name xs b

/-- Why `commitment`, `payload` or `parsePayload` refuses its input: the `reason` of an
`EvidenceError` (protocol.py:31-38). -/
inductive EvidenceReason where
  | encoding
  | payload
  deriving DecidableEq

namespace EvidenceReason

/-- The name in the Python reference, as ASCII bytes. -/
def name : EvidenceReason → List UInt8
  | .encoding => [101, 110, 99, 111, 100, 105, 110, 103]  -- "encoding"
  | .payload => [112, 97, 121, 108, 111, 97, 100]  -- "payload"

/-- Every value, in the order of the Python source. -/
def all : List EvidenceReason :=
  [.encoding, .payload]

/-- The value with exactly this name, if there is one. -/
def parse (b : List UInt8) : Option EvidenceReason :=
  ofName name all b

end EvidenceReason

/-- Why `decode` or `check` refuses a transaction: the `reason` of an `InvalidTransaction`
(ethereum.py:35-41). The lines of ethereum.py that raise each:
  encoding     100, 107 and 109 (`decode`), 126 (`encode_signed`)
  type         102
  signature    111, 115
  chain        135
  recipient    137, 142
  sender       140
  value        144
  access_list  146
  payload      151
  commitment   153
  gas          155
  fees         157
The docstring of `InvalidTransaction` (lines 36-37) also lists `nonce`; no line raises it, so it
is not a value here. -/
inductive TxReason where
  | encoding
  | type
  | signature
  | chain
  | recipient
  | sender
  | value
  | accessList
  | payload
  | commitment
  | gas
  | fees
  deriving DecidableEq

namespace TxReason

/-- The name in the Python reference, as ASCII bytes. -/
def name : TxReason → List UInt8
  | .encoding => [101, 110, 99, 111, 100, 105, 110, 103]  -- "encoding"
  | .type => [116, 121, 112, 101]  -- "type"
  | .signature => [115, 105, 103, 110, 97, 116, 117, 114, 101]  -- "signature"
  | .chain => [99, 104, 97, 105, 110]  -- "chain"
  | .recipient => [114, 101, 99, 105, 112, 105, 101, 110, 116]  -- "recipient"
  | .sender => [115, 101, 110, 100, 101, 114]  -- "sender"
  | .value => [118, 97, 108, 117, 101]  -- "value"
  | .accessList => [97, 99, 99, 101, 115, 115, 95, 108, 105, 115, 116]  -- "access_list"
  | .payload => [112, 97, 121, 108, 111, 97, 100]  -- "payload"
  | .commitment => [99, 111, 109, 109, 105, 116, 109, 101, 110, 116]  -- "commitment"
  | .gas => [103, 97, 115]  -- "gas"
  | .fees => [102, 101, 101, 115]  -- "fees"

/-- Every value, in the order in which ethereum.py first raises it (the docstring at lines 36-37
has another order: it puts `sender` last). -/
def all : List TxReason :=
  [.encoding, .type, .signature, .chain, .recipient, .sender, .value, .accessList, .payload,
   .commitment, .gas, .fees]

/-- The value with exactly this name, if there is one. -/
def parse (b : List UInt8) : Option TxReason :=
  ofName name all b

end TxReason

/-- What `check` may refuse a transaction with: a reason code (`reason`), or none (`noReason`).
`noReason` stands for the plain `ValueError` of ethereum.py:61, which carries no reason code: the
`TxIntent` that `check` builds at line 158, after its last test, raises it for a chain id of 0. -/
inductive TxRefusal where
  | reason (r : TxReason)
  | noReason
  deriving DecidableEq

/-- What a receipt says it is: `Receipt.package_kind` (protocol.py:122). -/
inductive PackageKind where
  | evidence
  | evidenceBeforeFinality
  | pendingRecordBackup
  deriving DecidableEq

namespace PackageKind

/-- The name in the Python reference, as ASCII bytes. -/
def name : PackageKind → List UInt8
  | .evidence => [101, 118, 105, 100, 101, 110, 99, 101]  -- "evidence"
  | .evidenceBeforeFinality => [101, 118, 105, 100, 101, 110, 99, 101, 95, 98, 101, 102, 111, 114, 101, 95, 102, 105, 110, 97, 108, 105, 116, 121]  -- "evidence_before_finality"
  | .pendingRecordBackup => [112, 101, 110, 100, 105, 110, 103, 95, 114, 101, 99, 111, 114, 100, 95, 98, 97, 99, 107, 117, 112]  -- "pending_record_backup"

/-- Every value, in the order of the Python source. -/
def all : List PackageKind :=
  [.evidence, .evidenceBeforeFinality, .pendingRecordBackup]

/-- The value with exactly this name, if there is one. -/
def parse (b : List UInt8) : Option PackageKind :=
  ofName name all b

end PackageKind

/-- What the document check was given: `InputKind` (protocol.py:146-148). -/
inductive InputKind where
  | pdf
  | digest
  deriving DecidableEq

namespace InputKind

/-- The name in the Python reference, as ASCII bytes. -/
def name : InputKind → List UInt8
  | .pdf => [112, 100, 102]  -- "pdf"
  | .digest => [100, 105, 103, 101, 115, 116]  -- "digest"

/-- Every value, in the order of the Python source. -/
def all : List InputKind :=
  [.pdf, .digest]

/-- The value with exactly this name, if there is one. -/
def parse (b : List UInt8) : Option InputKind :=
  ofName name all b

end InputKind

/-- `ChainStatus` (protocol.py:151-156). -/
inductive ChainStatus where
  | valid
  | invalid
  | pending
  | unavailable
  | notChecked
  deriving DecidableEq

namespace ChainStatus

/-- The name in the Python reference, as ASCII bytes. -/
def name : ChainStatus → List UInt8
  | .valid => [118, 97, 108, 105, 100]  -- "valid"
  | .invalid => [105, 110, 118, 97, 108, 105, 100]  -- "invalid"
  | .pending => [112, 101, 110, 100, 105, 110, 103]  -- "pending"
  | .unavailable => [117, 110, 97, 118, 97, 105, 108, 97, 98, 108, 101]  -- "unavailable"
  | .notChecked => [110, 111, 116, 95, 99, 104, 101, 99, 107, 101, 100]  -- "not_checked"

/-- Every value, in the order of the Python source. -/
def all : List ChainStatus :=
  [.valid, .invalid, .pending, .unavailable, .notChecked]

/-- The value with exactly this name, if there is one. -/
def parse (b : List UInt8) : Option ChainStatus :=
  ofName name all b

end ChainStatus

/-- `Finality` (protocol.py:159-162). `noInclusion` is Python's `NONE`, "none": no inclusion established. -/
inductive Finality where
  | noInclusion
  | included
  | finalized
  deriving DecidableEq

namespace Finality

/-- The name in the Python reference, as ASCII bytes. -/
def name : Finality → List UInt8
  | .noInclusion => [110, 111, 110, 101]  -- "none"
  | .included => [105, 110, 99, 108, 117, 100, 101, 100]  -- "included"
  | .finalized => [102, 105, 110, 97, 108, 105, 122, 101, 100]  -- "finalized"

/-- Every value, in the order of the Python source. -/
def all : List Finality :=
  [.noInclusion, .included, .finalized]

/-- The value with exactly this name, if there is one. -/
def parse (b : List UInt8) : Option Finality :=
  ofName name all b

end Finality

/-- The distinct outcomes the interface presents: `Outcome` (protocol.py:195-206). -/
inductive Outcome where
  | pdfConfirmed
  | digestConfirmed
  | confirmedNoFile
  | matchPending
  | pending
  | processing
  | completing
  | mismatch
  | invalid
  | unavailable
  deriving DecidableEq

namespace Outcome

/-- The name in the Python reference, as ASCII bytes. -/
def name : Outcome → List UInt8
  | .pdfConfirmed => [112, 100, 102, 95, 99, 111, 110, 102, 105, 114, 109, 101, 100]  -- "pdf_confirmed"
  | .digestConfirmed => [100, 105, 103, 101, 115, 116, 95, 99, 111, 110, 102, 105, 114, 109, 101, 100]  -- "digest_confirmed"
  | .confirmedNoFile => [99, 111, 110, 102, 105, 114, 109, 101, 100, 95, 110, 111, 95, 102, 105, 108, 101]  -- "confirmed_no_file"
  | .matchPending => [109, 97, 116, 99, 104, 95, 112, 101, 110, 100, 105, 110, 103]  -- "match_pending"
  | .pending => [112, 101, 110, 100, 105, 110, 103]  -- "pending"
  | .processing => [112, 114, 111, 99, 101, 115, 115, 105, 110, 103]  -- "processing"
  | .completing => [99, 111, 109, 112, 108, 101, 116, 105, 110, 103]  -- "completing"
  | .mismatch => [109, 105, 115, 109, 97, 116, 99, 104]  -- "mismatch"
  | .invalid => [105, 110, 118, 97, 108, 105, 100]  -- "invalid"
  | .unavailable => [117, 110, 97, 118, 97, 105, 108, 97, 98, 108, 101]  -- "unavailable"

/-- Every value, in the order of the Python source. -/
def all : List Outcome :=
  [.pdfConfirmed, .digestConfirmed, .confirmedNoFile, .matchPending, .pending, .processing, .completing, .mismatch, .invalid, .unavailable]

/-- The value with exactly this name, if there is one. -/
def parse (b : List UInt8) : Option Outcome :=
  ofName name all b

end Outcome

/-- `DocumentResult`: what was checked against the record, and whether its digest matches. -/
structure DocumentResult where
  inputKind : InputKind
  digestMatches : Bool

/-- `CommitmentResult`. -/
structure CommitmentResult where
  matched : Bool

/-- `ChainResult`, as far as `outcome` reads it. -/
structure ChainResult where
  status : ChainStatus
  finality : Finality

/-- `VerificationResult`. `document` is `none` when no file or fingerprint was checked. -/
structure VerificationResult where
  document : Option DocumentResult
  commitment : CommitmentResult
  chain : ChainResult
  evidenceReady : Bool

end Checker
