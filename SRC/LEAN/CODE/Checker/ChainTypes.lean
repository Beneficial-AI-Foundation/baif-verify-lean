module

prelude
public import Init.Data.List.Basic
public import Init.Data.UInt.Basic
public import CODE.Checker.Types
public import CODE.Checker.Api
public import CODE.Checker.Transaction

@[expose] public section

namespace Checker.Chain

/-- `SEARCH_BACK` (checks.py:69): blocks searched before the one a file names, by default. -/
def searchBack : Nat := 8

/-- `SEARCH_AHEAD` (checks.py:69): blocks searched after it, by default. -/
def searchAhead : Nat := 64

/-- `SEARCH_MOST` (checks.py:69): the largest `--search-back` or `--search-ahead`
(independent.py:161-162). -/
def searchMost : Nat := 7200

/-- `SIBLINGS` (checks.py:70): same-nonce candidates that a file's other attempts may add. locate
reads `others[:2 * SIBLINGS]` (checks.py:105). -/
def siblings : Nat := 16

/-- The status of a `Verdict` (checks.py:20-23; checks.py:6: verify.py's statuses, of which
`valid` is a normal return here). -/
inductive VerdictStatus where
  | invalid
  | inconsistent
  | unavailable

/-- `Verdict` (checks.py:20-23): how fresh_check or locate refuses, with its reason code. -/
structure Verdict where
  status : VerdictStatus
  reason : ChainReason

/-- `LOCAL` (checks.py:16-17): the reason code of a local check's refusal. `encoding`,
`signature`, `sender` give `signature`; `chain` gives `network`; `payload` and `commitment` give
`payload`; every other reason gives `intent`. -/
def localReason : TxReason → ChainReason
  | .encoding => .signature
  | .signature => .signature
  | .sender => .signature
  | .chain => .network
  | .payload => .payload
  | .commitment => .payload
  | .type => .intent
  | .recipient => .intent
  | .value => .intent
  | .accessList => .intent
  | .gas => .intent
  | .fees => .intent

/-- `Located` (checks.py:73-86): where a record's transaction is now, as the chain says. `time` is
the block's timestamp in seconds. The Python's `how` field is left out: the command never reads it
(it derives its notes from the printed facts; spec section 2.2, notes). -/
structure Located where
  raw : List UInt8
  txHash : List UInt8
  number : Nat
  blockHash : List UInt8
  index : Nat
  time : Nat
  status : Nat

/-- How a question failed, as the sub-machines tell it apart: an `unreachable` answer
(`ChainUnavailable("provider_unreachable")`, chain.py:171-172), an `rpcError` answer (`RpcError`),
or a result that fails its shape check (`ChainUnavailable("malformed_answer")`, chain.py:30-51).
Only locate reports the last one differently (checks.py:162-163). -/
inductive ProviderFail where
  | unreachable
  | rpcError
  | malformed

/-! ## Signature recoveries: the one counted helper -/

/-- A call that recovers a signature's sender, as the chain check makes it: the local check of
signed bytes (`ethereum.check(raw, chain_id=..., sender=..., expected_payload=...)`, checks.py:31,
101, 109, 150) or the decoding of a listed transaction's rebuilt bytes (`ethereum.decode`,
checks.py:146). -/
inductive Recovery where
  | check (raw : List UInt8) (chainId : Nat) (sender : List UInt8) (expected : List UInt8)
  | decode (raw : List UInt8)

/-- What a `Recovery` gave: the check's result, or the decoding's. -/
inductive Recovered where
  | checked (r : Except TxRefusal Transaction.Checked)
  | decoded (r : Except TxReason (Transaction.TxFields × List UInt8))

/-- The one place where the chain check calls `Transaction.check` and `Transaction.decodeTx`
. Each call is one signature recovery: the work `w` grows by 1. -/
def recover (w : Nat) : Recovery → Nat × Recovered
  | .check raw cid s pl => (w + 1, .checked (Transaction.check raw cid s (some pl)))
  | .decode raw => (w + 1, .decoded (Transaction.decodeTx raw))

end Checker.Chain

namespace Checker

/-! ## A procedure inside another -/

/-- A sub-procedure's move (`m`, over its own state type `σ`), as a move of the procedure that runs
it (over `τ`): a question is asked from the wrapped state `wrap s`; an end `x` goes on to `k x w`,
where `w` is the sub-procedure's work at its end (`work s`); a refusal stays a refusal, from the
wrapped state. `wrap` keeps the running total of the work: the work done before the sub-procedure
started plus `work s`. Every nested run (identity in fresh_check; identity, locate and fresh_check
in verify) is written with this one combinator, so that the fold `drive` of the outer step over the
answers is, piece by piece, the fold of the inner one. -/
def Move.within {σ τ α β : Type} (work : σ → Nat) (wrap : σ → τ) (k : α → Nat → Move τ β) :
    Move σ α → Move τ β
  | .ask q s => .ask q (wrap s)
  | .done x s => k x (work s)
  | .refused why s => .refused why (wrap s)

end Checker
