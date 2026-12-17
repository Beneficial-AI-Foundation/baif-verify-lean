module

prelude
public import Init.Data.List.Basic
public import Init.Data.UInt.Basic
public import CODE.Checker.Types
public import CODE.Checker.Api
public import CODE.Checker.ChainTypes
public import CODE.Checker.FreshCheck
public import CODE.Checker.Locate
public import CODE.Checker.Protocol
public import CODE.Checker.Keccak

@[expose] public section

namespace Checker

/-- A run of verify: `done r qs work` with the result `r`, `refused why qs`, or `starved qs`. -/
abbrev VRun := SubRun Report

/-! ## The conversions of independent.py:97-99 and :109 -/

/-- The value of decimal digits (the digits are not checked: the file's pattern
`^(0|[1-9][0-9]*)$` did that, protocol.py:73, 88-89). -/
def decValue (t : List UInt8) : Nat := t.foldl (fun n b => 10 * n + (b.toNat - 0x30)) 0

/-- `int()` of a decimal text (independent.py:97, :99): Python refuses more than 4300 digits, its
integer string limit (spec section 4b). -/
def intOfDigits (t : List UInt8) : Option Nat := if t.length ≤ 4300 then some (decValue t) else none

/-- A hexadecimal digit of either case and its value. -/
def hexNibble (b : UInt8) : Option Nat :=
  if 0x30 ≤ b ∧ b ≤ 0x39 then some (b.toNat - 0x30)
  else if 0x61 ≤ b ∧ b ≤ 0x66 then some (b.toNat - 0x61 + 10)
  else if 0x41 ≤ b ∧ b ≤ 0x46 then some (b.toNat - 0x41 + 10)
  else none

/-- `bytes.fromhex` on digits only, after the bytes `acc` (held the last first): `none` for an odd
count or a non-digit. A loop. -/
def bytesOfHexLoop : List UInt8 → List UInt8 → Option (List UInt8)
  | [], acc => some acc.reverse
  | [_], _ => none
  | a :: b :: rest, acc =>
    match hexNibble a, hexNibble b with
    | some x, some y => bytesOfHexLoop rest ((16 * x + y).toUInt8 :: acc)
    | _, _ => none

/-- `bytes.fromhex` on digits only (independent.py:98, :109): `none` where Python raises. -/
def bytesOfHex (t : List UInt8) : Option (List UInt8) := bytesOfHexLoop t []

/-- Every other attempt's `raw` through `bytes.fromhex`, in file order, after `acc` (held the last
first): `none` at the first that Python refuses (independent.py:109). A loop. -/
def bytesOfHexAllLoop : List (List UInt8) → List (List UInt8) → Option (List (List UInt8))
  | [], acc => some acc.reverse
  | o :: os, acc =>
    match bytesOfHex o with
    | some b => bytesOfHexAllLoop os (b :: acc)
    | none => none

/-- The sender's 20 bytes, from `0x` and 40 digits of either case (the address that
`Transaction.check` compares; ethereum.py:139). -/
def sender20Of (t : SignedTx) : Option (List UInt8) := bytesOfHex (t.sender.drop 2)

/-! ## The result (independent.py:84-85, 100-145) -/

/-- The commitment recomputed from the digest and the opening is the file's (independent.py:82-84). -/
def commitmentMatches (e : Evidence) : Bool :=
  match commitment e.documentSha256 e.opening with
  | .ok c => c == e.commitment
  | .error _ => false

/-- A chain result with the defaults of `ChainResult` (protocol.py:174-184): finality `none`,
every other field absent. -/
def bareChain (s : ChainStatus) (why : Option ChainReason) : ChainReport :=
  { status := s, finality := .noInclusion, reason := why, checkedAt := none, chainId := none,
    transactionHash := none, blockNumber := none, blockHash := none, provisionalTime := none,
    recordedTime := none }

/-- The facts verify states (independent.py:100-101, replaced at :112-113 by what locate found):
the chain id, the transaction hash, the block number and hash, `checkedAt` (`now`), and the
provisional time (the located block's). -/
structure ChainFacts where
  chainId : Nat
  txHash : List UInt8
  number : Nat
  blockHash : List UInt8
  checkedAt : Moment
  provisional : Option Moment

/-- A chain result with the facts (`ChainResult(..., **facts)`). -/
def factsChain (s : ChainStatus) (f : Finality) (why : Option ChainReason) (fs : ChainFacts) : ChainReport :=
  { status := s, finality := f, reason := why, checkedAt := some fs.checkedAt, chainId := some fs.chainId,
    transactionHash := some fs.txHash, blockNumber := some fs.number, blockHash := some fs.blockHash,
    provisionalTime := fs.provisional, recordedTime := none }

/-- Whether a verdict's status is `s`. -/
def verdictIs (v : Chain.Verdict) (s : Chain.VerdictStatus) : Bool :=
  match v.status, s with
  | .invalid, .invalid => true
  | .inconsistent, .inconsistent => true
  | .unavailable, .unavailable => true
  | _, _ => false

/-- `except Verdict as v` (independent.py:131-145), with the located transaction when locate found
one: not final (and not final evidence) is `pending`, `included`, or `execution` when the located
receipt failed; `not_in_final_history` is `pending`; an `inconsistent` verdict after locate found
something is `execution` (`invalid`) or `inconsistent_view` (`unavailable`) by the located status;
else the verdict's own status and reason. -/
def verdictChain (k : PackageKind) (loc : Option Chain.Located) (v : Chain.Verdict) (fs : ChainFacts) :
    ChainReport :=
  if v.reason = .notFinal ∧ k ≠ .evidence then
    factsChain .pending .included
      (some (if (loc.map Chain.Located.status).any (· ≠ 1) then .execution else .notFinal)) fs
  else if v.reason = .notInFinalHistory then factsChain .pending .noInclusion (some .notInFinalHistory) fs
  else if loc.isSome && verdictIs v .inconsistent then
    if (loc.map Chain.Located.status).any (· ≠ 1) then factsChain .invalid .noInclusion (some .execution) fs
    else factsChain .unavailable .noInclusion (some .inconsistentView) fs
  else if verdictIs v .unavailable then factsChain .unavailable .noInclusion (some v.reason) fs
  else factsChain .invalid .noInclusion (some v.reason) fs

/-- `any(start <= block.timestamp for start in starts)` (independent.py:119), in order: `some true`
at the first aware start at or before `t`, `none` at a start without offset met first (Python
raises `TypeError` comparing it), `some false` when none qualifies. -/
def startBy (t : Moment) : List StatedTime → Option Bool
  | [] => some false
  | .aware u :: rest => if u ≤ t then some true else startBy t rest
  | .naive _ :: _ => none

/-- Whether a stated time is the aware moment `t` (a time without offset never equals a block's
time, independent.py:117). -/
def awareAt (s : StatedTime) (t : Int) : Bool :=
  match s with
  | .aware u => u == t
  | .naive _ => false

/-- After fresh_check passed with the block `blk` (independent.py:115-123): final evidence that
states another time is `block_time`; a signer history with no start of the sender at or before the
block's time is `sender_not_in_signer_history` (`none` where Python raises); else `valid`, final,
with the block's time as the recorded time and no provisional time. -/
def validChain (e : Evidence) (inc : Inclusion) (st : Option (List StatedTime)) (blk : Chain.Block)
    (fs : ChainFacts) : Option ChainReport :=
  let t : Moment := blk.timestamp * 1000000
  if e.kind = .evidence ∧ awareAt inc.blockTime t = false then
    some (factsChain .invalid .noInclusion (some .blockTime) fs)
  else
    match st with
    | none => some { factsChain .valid .finalized none fs with provisionalTime := none, recordedTime := some t }
    | some starts =>
      match startBy t starts with
      | none => none
      | some false => some (factsChain .invalid .noInclusion (some .senderNotInSignerHistory) fs)
      | some true => some { factsChain .valid .finalized none fs with provisionalTime := none, recordedTime := some t }

/-- The result around a chain result (independent.py:84-85, 142-144): the document's comparison,
the commitment's, and the readiness (`evidence`, or early evidence that is `valid`). -/
def reportFor (e : Evidence) (doc : Option Document) (c : ChainReport) : Report :=
  { document := doc.map (fun d => ⟨d.kind, decide (d.digest = e.documentSha256)⟩),
    commitment := ⟨commitmentMatches e⟩, chain := c,
    evidenceReady := decide (e.kind = .evidence ∨ (e.kind = .evidenceBeforeFinality ∧ c.status = .valid)) }

/-! ## The machine -/

/-- What verify holds from its start to its end (independent.py:77-101): the evidence, the
document, the signer history, the window, `now`, and the conversions of :97-99 done: the
transaction `t` and inclusion `inc`, the chain id `cid`, the signed bytes `raw`, the block
number `n` and index `i`, the sender's 20 bytes `s20` and the expected payload `pl`. -/
structure VerifyCtx where
  e : Evidence
  doc : Option Document
  starts : Option (List StatedTime)
  back : Nat
  ahead : Nat
  now : Moment
  t : SignedTx
  inc : Inclusion
  cid : Nat
  raw : List UInt8
  n : Nat
  i : Nat
  s20 : List UInt8
  pl : List UInt8

/-- The file's facts (independent.py:100-101). -/
def VerifyCtx.facts (c : VerifyCtx) : ChainFacts := ⟨c.cid, c.t.hash, c.n, c.inc.blockHash, c.now, none⟩

/-- fresh_check's environment as verify builds it (independent.py:96-99, 112, 114). -/
def freshEnvFor (c : VerifyCtx) (raw th : List UInt8) (n : Nat) (bh : List UInt8) (i : Nat) : Chain.FreshEnv :=
  { chainId := c.cid, genesis := c.e.network.genesisHash, raw := raw, txHash := th, sender := c.s20,
    expected := c.pl, number := n, blockHash := bh, index := i }

/-- locate's environment as verify builds it (independent.py:108-110). -/
def locateEnvFor (c : VerifyCtx) (others : List (List UInt8)) : Chain.LocateEnv :=
  { chainId := c.cid, sender := c.t.sender, sender20 := c.s20, expected := c.pl, raw := c.raw,
    others := others, statedNumber := c.n, back := c.back, ahead := c.ahead }

/-- Where verify stands: running `check_identity`, locate or fresh_check, each with the work done
before it (`w`), or ended (no step is taken from there). fresh_check carries the located
transaction (if any) and the facts. -/
inductive VerifyStage where
  | identity (w : Nat) (s : Chain.IdentityState)
  | locate (w : Nat) (s : Chain.LocateState)
  | fresh (w : Nat) (loc : Option Chain.Located) (fs : ChainFacts) (s : Chain.FreshState)
  | ended

/-- verify's state between two answers: what it holds (`ctx`), the stage, and the work: every
signature recovery of the run, the sub-machines' included (the work before the running
sub-machine plus its own). No answer is kept but the one fresh_check holds for one step. -/
structure VerifyState where
  work : Nat
  ctx : VerifyCtx
  stage : VerifyStage

/-- What verify does once fresh_check ended (independent.py:114-145), with the work `w` at its end:
a verdict through `verdictChain`; `valid` through `validChain` (refused where Python raises). -/
def afterFresh (c : VerifyCtx) (loc : Option Chain.Located) (fs : ChainFacts) (x : Chain.FreshEnd) (w : Nat) :
    Move VerifyState Report :=
  match x with
  | .verdict v => .done (reportFor c.e c.doc (verdictChain c.e.kind loc v fs)) ⟨w, c, .ended⟩
  | .valid blk =>
    match validChain c.e c.inc c.starts blk fs with
    | none => .refused .naiveActiveFrom ⟨w, c, .ended⟩
    | some ch => .done (reportFor c.e c.doc ch) ⟨w, c, .ended⟩

/-- fresh_check started after the work `w`, inside verify. -/
def freshFrom (c : VerifyCtx) (loc : Option Chain.Located) (env : Chain.FreshEnv) (fs : ChainFacts) (w : Nat) :
    Move VerifyState Report :=
  (Chain.freshStart env).within Chain.FreshState.work
    (fun f => ⟨w + f.work, c, .fresh w loc fs f⟩) (fun x fw => afterFresh c loc fs x (w + fw))

/-- What verify does once locate ended, with the work `w` at its end: a verdict through
`verdictChain` with no located transaction and the file's facts; a found transaction replaces the
facts (its hash, height and block hash; its block's time as the provisional time) and is held to
by fresh_check (independent.py:111-114). -/
def afterLocate (c : VerifyCtx) (x : Chain.LocateEnd) (w : Nat) : Move VerifyState Report :=
  match x with
  | .verdict v => .done (reportFor c.e c.doc (verdictChain c.e.kind none v c.facts)) ⟨w, c, .ended⟩
  | .found l =>
    freshFrom c (some l) (freshEnvFor c l.raw l.txHash l.number l.blockHash l.index)
      ⟨c.cid, l.txHash, l.number, l.blockHash, c.now, some (l.time * 1000000)⟩ w

/-- What verify does once its own `check_identity` ended (independent.py:104-114), with the work `w`
at its end: `mismatch` is `wrong_network`, any failure `provider_unreachable`; on `pass`, early
evidence has its stated hash checked (`invalid`, `signature`), every other attempt's `raw`
converted (refused at the first odd one) and locate run; other evidence goes to fresh_check with
the file's block. -/
def afterIdentity (c : VerifyCtx) (x : Chain.IdentityEnd) (w : Nat) : Move VerifyState Report :=
  match x with
  | .failed _ =>
    .done (reportFor c.e c.doc (factsChain .unavailable .noInclusion (some .providerUnreachable) c.facts)) ⟨w, c, .ended⟩
  | .mismatch =>
    .done (reportFor c.e c.doc (factsChain .unavailable .noInclusion (some .wrongNetwork) c.facts)) ⟨w, c, .ended⟩
  | .pass =>
    if c.e.kind = .evidenceBeforeFinality then
      if Keccak.keccak256 c.raw ≠ c.t.hash then
        .done (reportFor c.e c.doc (factsChain .invalid .noInclusion (some .signature) c.facts)) ⟨w, c, .ended⟩
      else
        match bytesOfHexAllLoop c.e.otherAttempts [] with
        | none => .refused .attemptRaw ⟨w, c, .ended⟩
        | some others =>
          (Chain.locateStart (locateEnvFor c others)).within Chain.LocateState.work
            (fun l => ⟨w + l.work, c, .locate w l⟩) (fun x lw => afterLocate c x (w + lw))
    else freshFrom c none (freshEnvFor c c.raw c.t.hash c.n c.inc.blockHash c.i) c.facts w

/-- verify's first move (independent.py:85-104): the early endings of :90-95 (no transaction or
inclusion: `pending`, `no_inclusion_in_backup`; the commitment does not match: `not_checked`; an
empty signer history: `sender_not_in_signer_history`), each with no question and no work; the
conversions of :97-99, refused in their order where Python raises (`int` of the chain id,
`fromhex` of `raw`, `int` of the block number, then of the index); then identity's first question.
The sender's 20 bytes and the payload cannot fail for evidence that `validateEvidence` accepted
(the sender's pattern, a commitment of 32 bytes); where they would, the run is refused as for an
odd `raw`. -/
def verifyStart (e : Evidence) (doc : Option Document) (starts : Option (List StatedTime))
    (back ahead : Nat) (now : Moment) : Move VerifyState Report :=
  let dummy : VerifyCtx := ⟨e, doc, starts, back, ahead, now, ⟨[], [], []⟩,
    ⟨[], [], [], .naive 0⟩, 0, [], 0, 0, [], []⟩
  match e.transaction, e.inclusion with
  | some t, some inc =>
    if commitmentMatches e = false then .done (reportFor e doc (bareChain .notChecked none)) ⟨0, dummy, .ended⟩
    else if starts.any List.isEmpty then
      .done (reportFor e doc (bareChain .invalid (some .senderNotInSignerHistory))) ⟨0, dummy, .ended⟩
    else
      match intOfDigits e.network.chainId, bytesOfHex t.raw, intOfDigits inc.blockNumber,
          intOfDigits inc.transactionIndex with
      | none, _, _, _ => .refused .integerDigits ⟨0, dummy, .ended⟩
      | some _, none, _, _ => .refused .transactionRaw ⟨0, dummy, .ended⟩
      | some _, some _, none, _ => .refused .integerDigits ⟨0, dummy, .ended⟩
      | some _, some _, some _, none => .refused .integerDigits ⟨0, dummy, .ended⟩
      | some cid, some raw, some n, some i =>
        match sender20Of t, payload e.commitment with
        | some s20, .ok pl =>
          let c : VerifyCtx := ⟨e, doc, starts, back, ahead, now, t, inc, cid, raw, n, i, s20, pl⟩
          (Chain.identityStart cid e.network.genesisHash).within Chain.IdentityState.work
            (fun s => ⟨0 + s.work, c, .identity 0 s⟩) (fun x iw => afterIdentity c x (0 + iw))
        | _, _ => .refused .transactionRaw ⟨0, dummy, .ended⟩
  | _, _ => .done (reportFor e doc (bareChain .pending (some .noInclusionInBackup))) ⟨0, dummy, .ended⟩

/-- verify's next move on an answer: the running sub-machine's step, through `Move.within` (one
transition: the command's `step` calls this same function). An ended state takes no step (`drive`
stops at an end); if one is given, it is refused as an odd `raw` would be. -/
def verifyStep (s : VerifyState) (a : Answer) : Move VerifyState Report :=
  match s.stage with
  | .identity w is =>
    (Chain.identityStep is a).within Chain.IdentityState.work
      (fun is' => ⟨w + is'.work, s.ctx, .identity w is'⟩) (fun x iw => afterIdentity s.ctx x (w + iw))
  | .locate w l =>
    (Chain.locateStep l a).within Chain.LocateState.work
      (fun l' => ⟨w + l'.work, s.ctx, .locate w l'⟩) (fun x lw => afterLocate s.ctx x (w + lw))
  | .fresh w loc fs f =>
    (Chain.freshStep f a).within Chain.FreshState.work
      (fun f' => ⟨w + f'.work, s.ctx, .fresh w loc fs f'⟩) (fun x fw => afterFresh s.ctx loc fs x (w + fw))
  | .ended => .refused .transactionRaw s

/-- `verify(evidence, provider, document, signers, back, ahead)` (independent.py:77-144) for
evidence that `validateEvidence` accepted, with the answers consumed by position: the fold of
`verifyStep` (one definition, shared with the command's `step`). Complete.
  - `doc`: the document to compare, if any (`--pdf` or `--sha256`);
  - `starts`: the signer history's start times for the evidence's sender, as `signerStarts` read
    them (:89), or `none` when no signer history was given or the evidence has no transaction.
    `signerStarts` runs before verify because it can be refused before any question;
  - `back`, `ahead`: the search window (each at most `Chain.searchMost`);
  - `now`: the moment of :88, which reaches only `checkedAt`.
The conversions of :97-99 (`int()` of more than 4300 digits, `bytes.fromhex` of an odd `raw`)
and of :109 (an other attempt's odd `raw`, early evidence only, after the identity questions and
the stated hash) are refused where the Python raises. -/
def verifyRun (e : Evidence) (doc : Option Document) (starts : Option (List StatedTime))
    (back ahead : Nat) (now : Moment) (as : List Answer) : VRun :=
  drive verifyStep VerifyState.work (verifyStart e doc starts back ahead now) as []

end Checker
