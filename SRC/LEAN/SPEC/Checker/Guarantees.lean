/- Primary promises, in the order shown in the Challenge. -/
module

public import SPEC.Checker.Definitions

@[expose] public section

set_option autoImplicit false

namespace Checker.Specifications

open Checker.ChainRequirements Checker.ChainRequirements.Spec
open Checker.CommandFacts Checker.ProviderView

/-! ## Confirmation -/

def confirmation : Prop :=
  ∀ {i : Inputs} {es : List Event} {e : Evidence} {r : Report},
    run i es = some (.result e r) →
    (Confirmed (outcome r.toResult) ↔ (render (.result e r)).exit = 0) ∧
    (∀ a, parseArgs i.argv = .args a → (r.document = none ↔ a.pdf = none ∧ a.sha256 = none)) ∧
    (Confirmed (outcome r.toResult) →
      r.commitment.matched = true ∧ r.chain.status = .valid ∧ r.chain.finality = .finalized ∧
      (∃ ts, r.chain.recordedTime = some ts) ∧ r.evidenceReady = true ∧
      (e.kind = .evidence ∨ e.kind = .evidenceBeforeFinality) ∧
      ((r.document = some ⟨.pdf, true⟩ ∧
        (render (.result e r)).stdout = resultText .pdfConfirmed r ++ [10]) ∨
       (r.document = some ⟨.digest, true⟩ ∧
        (render (.result e r)).stdout = resultText .digestConfirmed r ++ [10]) ∨
       (r.document = none ∧
        (render (.result e r)).stdout = resultText .confirmedNoFile r ++ [10])))

def plannedSuccess : Prop :=
  ∀ (e : Evidence) (r : Report),
    plannedCode (.result e r) = 0 ↔ Confirmed (outcome r.toResult)

def reportDelivered : Prop :=
  ∀ {i : Inputs} {a : Args} {evs : List Event} {acts : List (Action × Event)}
    {j : JsonDoc} {doc : Option Document} {sj : Option JsonDoc} {e : Evidence}
    {st : Option (List StatedTime)} {ans : List Answer} {r : Report} {qs : List Question} {w : Nat},
    parseArgs i.argv = .args a →
    FilesOk a evs acts j doc sj →
    validateEvidence j = .ok e →
    StartsOk e sj st →
    (qs ≠ [] → rpcClass a.rpc = .ask) →
    verifyRun e doc st a.back a.ahead i.now ans = .done r qs w →
    run i (evs ++ ans.map .answer) = some (.result e r)

/-! ## Evidence -/

def evidenceBytes : Prop :=
  ∀ (i : Inputs) (es : List Event),
    (∀ e r, run i es = some (.result e r) →
      ∃ a b v, parseArgs i.argv = .args a ∧
        (trace i es)[0]? = some (.readFile a.evidence, .file (.bytes b)) ∧
        Text .file b.toList v ∧ evidenceOf v = some e ∧
        a.pdf ≠ some [] ∧ a.sha256 ≠ some []) ∧
    (∀ (pre : List ArgItem) (pdf joined : Bool) (tail : List (List UInt8)),
      pre.all (fun it => it.valuePlain && it.numberOk) = true →
      ¬ ((lastOpt pre .pdf).isSome = true ∧ (lastOpt pre .sha256).isSome = true) →
      firstStop pre = none →
      let item := ArgItem.opt (if pdf then .pdf else .sha256) [] joined
      let input : Inputs := ⟨argvOf pre ++ (item.tokens ++ tail), i.now⟩
      let err := Ending.usage (ReportContract.emptyDocument pdf)
      run input es = some err ∧ trace input es = [] ∧
        (render err).exit = 2 ∧ (render err).stdout = [])

def pdfMismatch : Prop :=
  ∀ {i : Inputs} {a : Args} {es : List Event} {e : Evidence} {r : Report}
    {p : List UInt8},
    parseArgs i.argv = .args a →
    a.pdf = some p →
    run i es = some (.result e r) →
    p ≠ [] ∧ ∃ dg, (trace i es)[1]? = some (.hashFile p, .digest (.digest dg)) ∧
      (outcome r.toResult = .mismatch ↔ dg ≠ e.documentSha256) ∧
      (dg ≠ e.documentSha256 → (render (.result e r)).exit = 1 ∧
        (render (.result e r)).stdout = resultText .mismatch r ++ [10])

def digestMismatch : Prop :=
  ∀ {i : Inputs} {es : List Event} {e : Evidence} {r : Report} {a : Args} {t : List UInt8},
    parseArgs i.argv = .args a →
    a.pdf = none →
    a.sha256 = some t →
    run i es = some (.result e r) →
    ∃ dg, digestOfText t = some dg ∧ dg.length = 32 ∧
      (outcome r.toResult = .mismatch ↔ dg ≠ e.documentSha256)

def confirmedTransaction : Prop :=
  ∀ {i : Inputs} {es : List Event} {e : Evidence} {r : Report},
    run i es = some (.result e r) →
    Confirmed (outcome r.toResult) →
    commitment e.documentSha256 e.opening = .ok e.commitment ∧
    ∃ t cid addr raw f, e.transaction = some t ∧ senderBytes t = some addr ∧
      pyInt e.network.chainId = some cid ∧ r.chain.chainId = some cid ∧
      r.chain.transactionHash = some (Keccak.keccak256 raw) ∧
      Transaction.decodeTx raw = .ok (f, addr) ∧ raw = 2 :: Rlp.encode (Transaction.itemOfTx f) ∧
      f.chainId = cid ∧ f.to = addr ∧ f.value = 0 ∧ payload e.commitment = .ok f.data

def finalEvidence : Prop :=
  ∀ {i : Inputs} {es : List Event} {e : Evidence} {r : Report},
    run i es = some (.result e r) →
    e.kind = .evidence →
    r.chain.status = .valid →
    ∃ t inc n ts, e.transaction = some t ∧ e.inclusion = some inc ∧
      r.chain.transactionHash = some t.hash ∧ pyInt inc.blockNumber = some n ∧
      r.chain.blockNumber = some n ∧ r.chain.blockHash = some inc.blockHash ∧
      r.chain.recordedTime = some ts ∧ inc.blockTime = .aware ts

def signerHistory : Prop :=
  ∀ {i : Inputs} {a : Args} {es : List Event} {e : Evidence} {r : Report}
    {p : List UInt8},
    parseArgs i.argv = .args a →
    a.signers = some p →
    run i es = some (.result e r) →
    r.chain.status = .valid →
    p ≠ [] ∧ ∃ b v t starts us ts,
      (.readFile p, .file (.bytes b)) ∈ trace i es ∧ Text .file b.toList v ∧
      e.transaction = some t ∧ signerStartsOf v e.network.chainId t.sender = .ok (some starts) ∧
      StatedTime.aware us ∈ starts ∧ r.chain.recordedTime = some ts ∧ us ≤ (ts : Int)

/-! ## Provider -/

def recordedTime : Prop :=
  ∀ {i : Inputs} {es : List Event} {e : Evidence} {r : Report} {ts : Moment},
    run i es = some (.result e r) →
    r.chain.recordedTime = some ts →
    let xs := exchanges (trace i es)
    r.chain.status = .valid ∧ r.chain.finality = .finalized ∧ r.chain.provisionalTime = none ∧
    ∃ p th n bh idx blk, xs.length = p + 4 ∧
      FreshPassed (xs.map Prod.fst) (xs.map Prod.snd) p th n bh idx blk ∧
      ts = blk.timestamp * 1000000 ∧ r.chain.transactionHash = some th ∧
      r.chain.blockNumber = some n ∧ r.chain.blockHash = some bh

def providerFailure : Prop :=
  ∀ {i : Inputs} {es : List Event} {e : Evidence} {r : Report},
    run i es = some (.result e r) →
    let xs := exchanges (trace i es)
    let unavailable := r.chain.status = .unavailable ∧ r.chain.recordedTime = none ∧
      ((outcome r.toResult = .unavailable ∧ (render (.result e r)).exit = 2) ∨
       (outcome r.toResult = .mismatch ∧ (render (.result e r)).exit = 1))
    (∀ (k : Nat) tag full d, xs[k]? = some (.block tag full, .result d) → Holds d .null →
      unavailable ∧ r.chain.reason = some .providerUnreachable) ∧
    (∀ (j : Nat) th d, (xs.map Prod.fst)[j]? = some (.block .finalized false) →
      xs[j+1]? = some (.receipt th, .result d) → Holds d .null →
      unavailable ∧ (r.chain.reason = some .providerUnreachable ∨ r.chain.reason = some .pruned)) ∧
    (∀ (k : Nat) q d, xs[k]? = some (q, .result d) → Chain.malformedFor q d = true →
      unavailable ∧ k + 1 = xs.length) ∧
    (∀ (k : Nat) seen q reply, xs[k]? = some (q, (checkedAnswer seen q reply).2) →
      (reply = .unreachable ∨ reply = .rpcError ∨
        ∃ d, reply = .result d ∧ (WrongReply q d ∨ ∃ x old, observe q d = some x ∧
          old ∈ seen ∧ (¬ Compatible old x ∨ ¬ ReceiptIndex q d old x ∨ ¬ OtherAttempt seen old x))) →
      unavailable ∧ r.chain.reason = some .providerUnreachable ∧ k + 1 = xs.length)

end Checker.Specifications
