module

prelude
public import Init.Data.List.Basic
public import Init.Data.UInt.Basic
public import Init.Data.ByteArray.Basic
public import Checker.Types

@[expose] public section

namespace Checker

/-! ## JSON, as the run reads it -/

/-- A slice of a JSON text: the bytes `text[start]` to `text[stop - 1]`, which hold one JSON
value. `httpAnswer` makes one for the `result` of every answer it accepts, after its scan has
checked the whole body; the evidence and the signers file are read the same way (the bytes are read by index, never copied into a list or a tree). -/
structure JsonDoc where
  text : ByteArray
  start : Nat
  stop : Nat

/-! ## Questions and answers -/

/-- Which block `eth_getBlockByNumber` asks for: the finalized head, or a number (`_tag`,
chain.py:154-155; the checker uses no other tag, spec section 1.1). -/
inductive BlockTag where
  | finalized
  | num (n : Nat)

/-- One question to the provider: the four read methods that the checker uses (chain.py:174-190;
spec section 1.1), nothing else. `eth_getBlockByNumber` serves both `block` (`full = false`) and
`full_block` (`full = true`).
  - `receipt h`: `h` is the transaction hash, 32 bytes, sent as `0x` and 64 lower-case digits.
  - `nonce sender`: `eth_getTransactionCount` at `finalized`. `sender` is the evidence's
    `transaction.sender` exactly as the file wrote it (ASCII, either letter case): checks.py:129
    passes it on, and chain.py:190 sends it unchanged (spec section 1.1). It is not the 20 bytes
    that `Transaction.check` compares. -/
inductive Question where
  | chainId
  | block (tag : BlockTag) (full : Bool)
  | receipt (h : List UInt8)
  | nonce (sender : List UInt8)

/-- What one question got back, as `Provider._call` sees it (chain.py:166-172; spec section 1.2,
last paragraph): a JSON-RPC result (which may be `null`), a JSON-RPC error, or nothing usable.
The error carries neither code nor message: the checker reads neither (spec section 1.2 item 7). -/
inductive Answer where
  | result (v : JsonDoc)
  | rpcError
  | unreachable

/-- What the shell got for one HTTP POST: nothing usable (every failure that httpx raises as
`HTTPError` or `OSError`, the deadline included), or a reply with its status, its headers in the
order received (repeated headers kept apart; `httpAnswer` joins them as httpx does) and its body
as read, at most `answerCap + 1` bytes. -/
inductive HttpReply where
  | failed
  | reply (status : Nat) (headers : List (List UInt8 × List UInt8)) (body : ByteArray)

/-- The most bytes one answer may have: `FULL_BLOCK_BYTES` (independent.py:36), the `max_bytes`
that `main` gives the provider (independent.py:147). A body of exactly this many bytes is read;
one more is refused (transport.py:47-52). -/
def answerCap : Nat := 33554432

/-! ## Times -/

/-- A moment in UTC: microseconds since 1970-01-01T00:00:00Z. The clock (`now`), block times
(seconds times 1,000,000) and the times of a result. -/
abbrev Moment := Nat

/-- A date and time as a file states it (`inclusion.blockTime` through pydantic, a signer's
`activeFrom` through `datetime.fromisoformat`), in the one form both readers share and the Lean
reads (`Spec.timeOf` in Checker/ChainRequirements.lean; other forms are refused: DIS-28, DIS-29): an
instant, in microseconds from
1970-01-01T00:00:00Z (negative before it), or a time with no offset, counted the same way from
1970-01-01T00:00:00 of no zone. The Python compares an instant with a block's time; a time with
no offset is unequal to every block time (independent.py:117) and cannot be ordered against one
(a `TypeError` at independent.py:119). -/
inductive StatedTime where
  | aware (us : Int)
  | naive (us : Int)

/-- `Network` (protocol.py:72-75). `chainId` is the decimal string as the file wrote it (pattern
`^(0|[1-9][0-9]*)$`): `int()` converts it only at independent.py:97, where more than 4300 digits
raise. `genesisHash` is the 32 bytes of `0x` and 64 lower-case digits, or none (an unpinned
development chain). -/
structure Network where
  chainId : List UInt8
  genesisHash : Option (List UInt8)

/-- `SignedTransaction` (protocol.py:78-83).
  - `raw`: the hexadecimal digits after `0x`, as written (pattern `^0x02[0-9a-f]+$`, at most 1024
    characters; an odd number of digits is valid here and raises only where `bytes.fromhex`
    meets it, independent.py:98 and :109).
  - `hash`: the 32 bytes of `0x` and 64 lower-case digits.
  - `sender`: the string as written, `0x` and 40 digits of either case (ASCII). -/
structure SignedTx where
  raw : List UInt8
  hash : List UInt8
  sender : List UInt8

/-- `Inclusion` (protocol.py:86-95). `blockNumber` and `transactionIndex` are decimal strings as
written (converted at independent.py:99); `blockHash` the 32 bytes. -/
structure Inclusion where
  blockNumber : List UInt8
  blockHash : List UInt8
  transactionIndex : List UInt8
  blockTime : StatedTime

/-- A validated evidence document (`Receipt`, protocol.py:114-143), as far as the checker reads
it. `documentSha256`, `opening` and `commitment` are 32 bytes each (64 lower-case digits).
`otherAttempts` holds each other attempt's `transaction.raw` digits after `0x`, in file order.
`hasFinality` says whether `finality` is there.

Two facts of the spelling, which the command's last lines read from the raw JSON by camelCase key
(independent.py:181 and:190), while pydantic accepts either spelling (`populate_by_name`,
protocol.py:69). When a file holds both spellings of one field, pydantic refuses the snake_case
one as an extra field; so a camelCase key that is present is the one validated.
  - `camelKind`: the top-level object spells `packageKind` in camelCase;
  - `camelBlockNumber`: `inclusion` is there and spells `blockNumber` in camelCase. -/
structure Evidence where
  kind : PackageKind
  documentSha256 : List UInt8
  opening : List UInt8
  commitment : List UInt8
  network : Network
  transaction : Option SignedTx
  inclusion : Option Inclusion
  hasFinality : Bool
  otherAttempts : List (List UInt8)
  camelKind : Bool
  camelBlockNumber : Bool

/-- What the document check was given (`document`, independent.py:85): the kind, and the digest
to compare. A PDF's digest has 32 bytes; a `--sha256` digest has whatever length
`bytes.fromhex` gave (no length check: spec section 3.2). -/
structure Document where
  kind : InputKind
  digest : List UInt8

/-! ## The result -/

/-- Every reason code that `verify` can put into a chain result (spec section 2.3, "Every chain
result verify can make", and section 4c). `canonical` exists in no checker module, and
`providers_disagree` needs the fallback provider that `verify` never passes
(independent.py:114), so neither is here. -/
inductive ChainReason where
  | noInclusionInBackup
  | senderNotInSignerHistory
  | signature
  | network
  | payload
  | intent
  | blockTime
  | contradictsFinalizedHistory
  | execution
  | nonceUsedByOtherTransaction
  | notFinal
  | notInFinalHistory
  | pruned
  | inconsistentView
  | notLocated
  | usedBeforeWindow
  | nonceUsedByUnreadableTransaction
  | malformedAnswer
  | wrongNetwork
  | providerUnreachable
  deriving DecidableEq

namespace ChainReason

/-- The code in the Python reference, as ASCII bytes. -/
def name : ChainReason → List UInt8
  | .noInclusionInBackup => [110, 111, 95, 105, 110, 99, 108, 117, 115, 105, 111, 110, 95, 105, 110, 95, 98, 97, 99, 107, 117, 112]  -- "no_inclusion_in_backup"
  | .senderNotInSignerHistory => [115, 101, 110, 100, 101, 114, 95, 110, 111, 116, 95, 105, 110, 95, 115, 105, 103, 110, 101, 114, 95, 104, 105, 115, 116, 111, 114, 121]  -- "sender_not_in_signer_history"
  | .signature => [115, 105, 103, 110, 97, 116, 117, 114, 101]  -- "signature"
  | .network => [110, 101, 116, 119, 111, 114, 107]  -- "network"
  | .payload => [112, 97, 121, 108, 111, 97, 100]  -- "payload"
  | .intent => [105, 110, 116, 101, 110, 116]  -- "intent"
  | .blockTime => [98, 108, 111, 99, 107, 95, 116, 105, 109, 101]  -- "block_time"
  | .contradictsFinalizedHistory => [99, 111, 110, 116, 114, 97, 100, 105, 99, 116, 115, 95, 102, 105, 110, 97, 108, 105, 122, 101, 100, 95, 104, 105, 115, 116, 111, 114, 121]  -- "contradicts_finalized_history"
  | .execution => [101, 120, 101, 99, 117, 116, 105, 111, 110]  -- "execution"
  | .nonceUsedByOtherTransaction => [110, 111, 110, 99, 101, 95, 117, 115, 101, 100, 95, 98, 121, 95, 111, 116, 104, 101, 114, 95, 116, 114, 97, 110, 115, 97, 99, 116, 105, 111, 110]  -- "nonce_used_by_other_transaction"
  | .notFinal => [110, 111, 116, 95, 102, 105, 110, 97, 108]  -- "not_final"
  | .notInFinalHistory => [110, 111, 116, 95, 105, 110, 95, 102, 105, 110, 97, 108, 95, 104, 105, 115, 116, 111, 114, 121]  -- "not_in_final_history"
  | .pruned => [112, 114, 117, 110, 101, 100]  -- "pruned"
  | .inconsistentView => [105, 110, 99, 111, 110, 115, 105, 115, 116, 101, 110, 116, 95, 118, 105, 101, 119]  -- "inconsistent_view"
  | .notLocated => [110, 111, 116, 95, 108, 111, 99, 97, 116, 101, 100]  -- "not_located"
  | .usedBeforeWindow => [117, 115, 101, 100, 95, 98, 101, 102, 111, 114, 101, 95, 119, 105, 110, 100, 111, 119]  -- "used_before_window"
  | .nonceUsedByUnreadableTransaction => [110, 111, 110, 99, 101, 95, 117, 115, 101, 100, 95, 98, 121, 95, 117, 110, 114, 101, 97, 100, 97, 98, 108, 101, 95, 116, 114, 97, 110, 115, 97, 99, 116, 105, 111, 110]  -- "nonce_used_by_unreadable_transaction"
  | .malformedAnswer => [109, 97, 108, 102, 111, 114, 109, 101, 100, 95, 97, 110, 115, 119, 101, 114]  -- "malformed_answer"
  | .wrongNetwork => [119, 114, 111, 110, 103, 95, 110, 101, 116, 119, 111, 114, 107]  -- "wrong_network"
  | .providerUnreachable => [112, 114, 111, 118, 105, 100, 101, 114, 95, 117, 110, 114, 101, 97, 99, 104, 97, 98, 108, 101]  -- "provider_unreachable"

end ChainReason

/-- `ChainResult` in full (protocol.py:174-184). Absent values are `none`, printed as `null`.
  - `chainId`, `blockNumber`: the numbers whose decimal strings the Python holds;
  - `transactionHash`, `blockHash`: the 32 bytes whose `0x` form the Python holds;
  - `checkedAt`, `provisionalTime`, `recordedTime`: moments (microseconds, UTC). -/
structure ChainReport where
  status : ChainStatus
  finality : Finality
  reason : Option ChainReason
  checkedAt : Option Moment
  chainId : Option Nat
  transactionHash : Option (List UInt8)
  blockNumber : Option Nat
  blockHash : Option (List UInt8)
  provisionalTime : Option Moment
  recordedTime : Option Moment

/-- `VerificationResult` in full (protocol.py:187-192). -/
structure Report where
  document : Option DocumentResult
  commitment : CommitmentResult
  chain : ChainReport
  evidenceReady : Bool

/-- What `outcome` reads of a result (`Checker.VerificationResult`, Checker/Types.lean). -/
def Report.toResult (r : Report) : VerificationResult :=
  { document := r.document, commitment := r.commitment,
    chain := { status := r.chain.status, finality := r.chain.finality },
    evidenceReady := r.evidenceReady }

/-! ## How a run ends -/

/-- Where the Lean stops because the Python has no outcome: it raises an exception that nothing
catches (spec section 4b). Each is reached exactly where the Python raises, in the same order of
evaluation. The inputs on which the Python's behaviour is
an accident of its libraries are refused elsewhere: a provider's answer becomes `unreachable` or a
malformed answer, an argument becomes a usage error.
  - `evidenceFile`: the evidence file cannot be read, or is not a JSON text the Lean reads
    (independent.py:163-164);
  - `pdfFile`: the `--pdf` file cannot be read (:166-168);
  - `sha256Text`: `--sha256` is not hexadecimal as `bytes.fromhex` reads it (:170);
  - `signersFile`: the `--signers` file cannot be read, or is not a JSON text the Lean reads
    (:172-174);
  - `signersShape`: the signer history has a shape that `_signer_starts` cannot read
    (:71-74: `AttributeError`, `TypeError`, `KeyError`, or `ValueError` for an `activeFrom`
    that is no date), or the sender's `activeFrom` is a date in a form outside `Spec.timeOf`
    (Checker/ChainRequirements.lean), which the Lean refuses where `datetime.fromisoformat` may
    accept it;
  - `transactionRaw`: `transaction.raw` has an odd number of digits (:98);
  - `attemptRaw`: early evidence, an other attempt's `raw` has an odd number of digits (:109);
  - `integerDigits`: `chainId`, `blockNumber` or `transactionIndex` has more than 4300 digits
    (Python's limit for `int()`, lines 97 and 99);
  - `chainIdZero`: the chain id is 0: `TxIntent` raises a plain `ValueError`
    (ethereum.py:61, through line 158; `Transaction.check` gives `TxRefusal.noReason`);
  - `naiveActiveFrom`: the sender's `activeFrom` has no offset and is compared with the block's
    time (:119);
  - `blockNumberKey`: the note's test would read `inclusion.blockNumber` by its camelCase key from
    a file that spelled it `block_number` (`KeyError`, line 190; see `Ending.printsThenRefuses`). The
    Python raises after printing the result; the Lean prints none (DIS-23);
  - `rpcUrl`: at the first question, the `--rpc` value is in neither of the classes the Lean
    asks at or answers for (`rpcClass`, Checker/Rpc.lean; `Spec.rpcClassOf`): httpx raises
    there for some URLs, and for the
    others it is the Lean's own limit. -/
inductive Refusal where
  | evidenceFile
  | pdfFile
  | sha256Text
  | signersFile
  | signersShape
  | transactionRaw
  | attemptRaw
  | integerDigits
  | chainIdZero
  | naiveActiveFrom
  | blockNumberKey
  | rpcUrl
  deriving DecidableEq

namespace Refusal

/-- The site's name in the one line that a refused run prints. These names are the Lean's own;
the Python prints a traceback instead. -/
def name : Refusal → List UInt8
  | .evidenceFile => [101, 118, 105, 100, 101, 110, 99, 101, 95, 102, 105, 108, 101]  -- "evidence_file"
  | .pdfFile => [112, 100, 102, 95, 102, 105, 108, 101]  -- "pdf_file"
  | .sha256Text => [115, 104, 97, 50, 53, 54, 95, 116, 101, 120, 116]  -- "sha256_text"
  | .signersFile => [115, 105, 103, 110, 101, 114, 115, 95, 102, 105, 108, 101]  -- "signers_file"
  | .signersShape => [115, 105, 103, 110, 101, 114, 115, 95, 115, 104, 97, 112, 101]  -- "signers_shape"
  | .transactionRaw => [116, 114, 97, 110, 115, 97, 99, 116, 105, 111, 110, 95, 114, 97, 119]  -- "transaction_raw"
  | .attemptRaw => [97, 116, 116, 101, 109, 112, 116, 95, 114, 97, 119]  -- "attempt_raw"
  | .integerDigits => [105, 110, 116, 101, 103, 101, 114, 95, 100, 105, 103, 105, 116, 115]  -- "integer_digits"
  | .chainIdZero => [99, 104, 97, 105, 110, 95, 105, 100, 95, 122, 101, 114, 111]  -- "chain_id_zero"
  | .naiveActiveFrom => [110, 97, 105, 118, 101, 95, 97, 99, 116, 105, 118, 101, 95, 102, 114, 111, 109]  -- "naive_active_from"
  | .blockNumberKey => [98, 108, 111, 99, 107, 95, 110, 117, 109, 98, 101, 114, 95, 107, 101, 121]  -- "block_number_key"
  | .rpcUrl => [114, 112, 99, 95, 117, 114, 108]  -- "rpc_url"

end Refusal

/-! ## What a sub-machine did with its answers -/

inductive SubRun (α : Type) where
  | done (x : α) (qs : List Question) (work : Nat)
  | refused (why : Refusal) (qs : List Question) (work : Nat)
  | starved (qs : List Question) (work : Nat)

/-- The questions a sub-run asked, in order. -/
def SubRun.questions {α : Type} : SubRun α → List Question
  | .done _ qs _ => qs
  | .refused _ qs _ => qs
  | .starved qs _ => qs

/-- The logical work counter returned by a sub-run. -/
def SubRun.work {α : Type} : SubRun α → Nat
  | .done _ _ w => w
  | .refused _ _ w => w
  | .starved _ w => w

/-- The same run with its end mapped by `f`. -/
def SubRun.map {α β : Type} (f : α → β) : SubRun α → SubRun β
  | .done x qs w => .done (f x) qs w
  | .refused why qs w => .refused why qs w
  | .starved qs w => .starved qs w

inductive Move (σ α : Type) where
  | ask (q : Question) (s : σ)
  | done (x : α) (s : σ)
  | refused (why : Refusal) (s : σ)

/-- The fold of a procedure's `step` over the answers, from its pending move, with the questions
asked so far in reverse order in `acc`. `work` reads the work counted in a state. -/
def drive {σ α : Type} (step : σ → Answer → Move σ α) (work : σ → Nat) :
    Move σ α → List Answer → List Question → SubRun α
  | .done x s, _, acc => .done x acc.reverse (work s)
  | .refused why s, _, acc => .refused why acc.reverse (work s)
  | .ask q s, [], acc => .starved (q :: acc).reverse (work s)
  | .ask q s, a :: as, acc => drive step work (step s a) as (q :: acc)

inductive Ending where
  | result (e : Evidence) (r : Report)
  | notEvidence (location : List UInt8)
  | usage (message : List UInt8)
  | help
  | refused (why : Refusal)

/-- Whether the command's last lines treat the file as evidence made before finality: they read
`packageKind` from the raw JSON by its camelCase key (independent.py:181). A file that spelled it
`package_kind` is not treated so, whatever its kind . -/
def Evidence.rawEarly (e : Evidence) : Bool :=
  e.camelKind && (match e.kind with
    | .evidenceBeforeFinality => true
    | _ => false)

/-- Whether the Python, after printing the result, raises `KeyError` at independent.py:190: the
file is treated as early (`rawEarly`), the chain result has an inclusion (finality is not
`none`), its transaction hash is the file's (so the test of :188 is false and :190 is evaluated),
and the file spelled `inclusion.blockNumber` in snake_case. -/
def Ending.printsThenRefuses (e : Evidence) (r : Report) : Bool :=
  e.rawEarly
    && (match r.chain.finality with
        | .noInclusion => false
        | _ => true)
    && (match r.chain.transactionHash, e.transaction with
        | some h, some t => h == t.hash
        | _, _ => false)
    && !e.camelBlockNumber

end Checker
