module

public import Checker.CommandFacts

public section

set_option autoImplicit false

namespace Checker.Guarantees

open Checker.ChainRequirements Checker.ChainRequirements.Spec
open Checker.CommandFacts Checker.ProviderView

/-- When the command gives a report, exit code zero means exactly a confirmation, marked in JSON as a matching PDF, a matching fingerprint or no comparison.
Confirmation requires a matching commitment, a valid and final chain result with a recorded time, and ready evidence marked final or early, with no comparison exactly when both document options were omitted.
For real records we trust the shell, the node's answers, SHA-256, Keccak-256 and ECDSA. -/
theorem confirmation {i : Inputs} {es : List Event} {e : Evidence} {r : Report}
    (hr : run i es = some (.result e r)) :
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
        (render (.result e r)).stdout = resultText .confirmedNoFile r ++ [10]))) := by
  refine ⟨success e r, fun _ ha => (A7_run ha hr).1, fun hc => ?_⟩
  obtain ⟨hm,hv,hf,ha,ho⟩ := (X42_confirmation e r).mp ((success e r).mp hc)
  obtain ⟨_,_,_,_,_,_,_,h⟩ := run_result_of hr
  obtain ⟨_,_,_,_,_,_,_,_,_,ht,_⟩ := R8 h hv
  exact ⟨hm,hv,hf,⟨_,ht⟩,ha,((X4 h).mp ha).imp_right And.left,ho⟩

/-- If the parsed options include a PDF and the command returns a report, the path is nonempty and the second step gets its fingerprint.
The outcome is mismatch exactly when the fingerprints in that step and the evidence differ, in which case the JSON says mismatch and the exit code is 1.
We trust the shell and SHA-256 for the file fingerprint, and the node's answers, Keccak-256 and ECDSA for the chain check. -/
theorem pdfMismatch {i : Inputs} {a : Args} {es : List Event} {e : Evidence} {r : Report}
    {p : List UInt8} (ha : parseArgs i.argv = .args a) (hp : a.pdf = some p)
    (hr : run i es = some (.result e r)) :
    p ≠ [] ∧ ∃ dg, (trace i es)[1]? = some (.hashFile p, .digest (.digest dg)) ∧
      (outcome r.toResult = .mismatch ↔ dg ≠ e.documentSha256) ∧
      (dg ≠ e.documentSha256 → (render (.result e r)).exit = 1 ∧
        (render (.result e r)).stdout = resultText .mismatch r ++ [10]) := by
  obtain ⟨_,_,_,doc,ha',_,_,_,hc,hp'⟩ := inputsOfResult hr
  cases ha.symm.trans ha'
  refine ⟨fun he => (A7_nonempty ha).1 (he ▸ hp), ?_⟩
  obtain ⟨dg,ht,rfl⟩ := hp' p hp
  obtain ⟨_,_,_,_,hv,_⟩ := hc
  have hd := (fields hv).1
  have iffDiff : outcome r.toResult = .mismatch ↔ dg ≠ e.documentSha256 := by
    rw [outcome_eq_mismatch_iff]
    simp [Report.toResult, hd]
  refine ⟨dg,ht,iffDiff,fun h => ?_⟩
  rw [X7_result, (X8_result e r).1, iffDiff.mpr h, X8_text]
  exact ⟨rfl,rfl⟩

/-- A recorded time in a report is the reported block’s time, with a valid final chain result and no provisional time.
In the last four replies, a successful receipt and the block agree on the transaction’s position, and both surrounding finality checks cover that block with at most a one-block drop and equal hashes at equal heights.
We trust the shell, the node's answers, SHA-256, Keccak-256 and ECDSA. -/
theorem recordedTime {i : Inputs} {es : List Event} {e : Evidence} {r : Report} {ts : Moment}
    (hr : run i es = some (.result e r)) (ht : r.chain.recordedTime = some ts) :
    let xs := exchanges (trace i es)
    r.chain.status = .valid ∧ r.chain.finality = .finalized ∧ r.chain.provisionalTime = none ∧
    ∃ p th n bh idx blk, xs.length = p + 4 ∧
      FreshPassed (xs.map Prod.fst) (xs.map Prod.snd) p th n bh idx blk ∧
      ts = blk.timestamp * 1000000 ∧ r.chain.transactionHash = some th ∧
      r.chain.blockNumber = some n ∧ r.chain.blockHash = some bh := by
  obtain ⟨_,_,_,_,_,_,_,_,⟨_,_,_,_,h,hxs⟩,_⟩ := inputsOfResult hr
  have hv := (fields h).2.1 ts ht
  rcases hxs with ⟨rfl,rfl⟩ | ⟨_,hu⟩
  · obtain ⟨p,th,n,bh,idx,blk,hlen,hf,hfin,ht',hp,hth,hn,hbh,_⟩ := R8 h hv
    rw [List.length_map] at hlen
    exact ⟨hv,hfin,hp,p,th,n,bh,idx,blk,hlen,hf,Option.some.inj (ht.symm.trans ht'),hth,hn,hbh⟩
  · cases hv.symm.trans hu

/-- For every confirmation, the fingerprint and the secret value in the evidence reproduce its commitment.
The reported transaction hash is the Keccak-256 of a signed type 2 transaction on the chain named in the evidence and report, carrying that commitment and sending zero value from the stated sender to itself.
We trust the shell, the node's answers, SHA-256, Keccak-256 and ECDSA. -/
theorem confirmedTransaction {i : Inputs} {es : List Event} {e : Evidence} {r : Report}
    (hr : run i es = some (.result e r)) (hc : Confirmed (outcome r.toResult)) :
    commitment e.documentSha256 e.opening = .ok e.commitment ∧
    ∃ t cid addr raw f, e.transaction = some t ∧ senderBytes t = some addr ∧
      pyInt e.network.chainId = some cid ∧ r.chain.chainId = some cid ∧
      r.chain.transactionHash = some (Keccak.keccak256 raw) ∧
      Transaction.decodeTx raw = .ok (f, addr) ∧ raw = 2 :: Rlp.encode (Transaction.itemOfTx f) ∧
      f.chainId = cid ∧ f.to = addr ∧ f.value = 0 ∧ payload e.commitment = .ok f.data := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := run_result_of hr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hth,_,_,t,cid,addr,pl,raw,ck,ht,hm,hcid,hc',ha,hpl,hck,hhash,_⟩ :=
    R8 h (validOfConfirmation (e := e) hc)
  obtain ⟨f,hd,hraw,_,hchain,_,_,hto,hval,_,hdata,_,_,_,_,_,_,_,_,_,rfl⟩ :=
    Transaction.check_some_ok hck
  rw [← hhash] at hth
  exact ⟨commitmentValue hm,t,cid,addr,raw,f,ht,ha,hcid,hc',hth,hd,hraw,hchain,hto,hval,hdata.symm ▸ hpl⟩

/-- When the evidence is marked final and the command reports a valid chain result, the reported transaction hash, block number and block hash match the evidence.
The block time in the evidence includes a UTC offset and equals the recorded time.
We trust the shell, the node's answers, SHA-256, Keccak-256 and ECDSA. -/
theorem finalEvidence {i : Inputs} {es : List Event} {e : Evidence} {r : Report}
    (hr : run i es = some (.result e r)) (hk : e.kind = .evidence) (hv : r.chain.status = .valid) :
    ∃ t inc n ts, e.transaction = some t ∧ e.inclusion = some inc ∧
      r.chain.transactionHash = some t.hash ∧ pyInt inc.blockNumber = some n ∧
      r.chain.blockNumber = some n ∧ r.chain.blockHash = some inc.blockHash ∧
      r.chain.recordedTime = some ts ∧ inc.blockTime = .aware ts := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := run_result_of hr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hth,hn,hbh,t,_,_,_,_,_,ht,_,_,_,_,_,_,_,hf⟩ := R8 h hv
  obtain ⟨inc,hi,hnum,hhash,_,htx⟩ := hf (by simp [hk])
  obtain ⟨_,ts,hi',hts,hdate⟩ := X3_valid h hk hv
  cases hi.symm.trans hi'
  exact ⟨t,inc,_,ts,ht,hi,htx ▸ hth,hnum,hn,hhash.symm ▸ hbh,hts,hdate⟩

/-- If the parsed options specify a signer file and the report gives a valid chain result, the command read bytes from that nonempty path.
Under the checker's JSON rules those bytes give a start time with a UTC offset for the stated sender and chain no later than the recorded time.
We trust the file, the shell, the node's answers, SHA-256, Keccak-256 and ECDSA. -/
theorem signerHistory {i : Inputs} {a : Args} {es : List Event} {e : Evidence} {r : Report}
    {p : List UInt8} (ha : parseArgs i.argv = .args a) (hp : a.signers = some p)
    (hr : run i es = some (.result e r)) (hv : r.chain.status = .valid) :
    p ≠ [] ∧ ∃ b v t starts us ts,
      (.readFile p, .file (.bytes b)) ∈ trace i es ∧ Text .file b.toList v ∧
      e.transaction = some t ∧ signerStartsOf v e.network.chainId t.sender = .ok (some starts) ∧
      StatedTime.aware us ∈ starts ∧ r.chain.recordedTime = some ts ∧ us ≤ (ts : Int) := by
  obtain ⟨hne,b,j,t,starts,us,ts,hm,hs,_,ht,hst,hrest⟩ := A4_run ha hp hr hv
  obtain ⟨_,_,_,v,htext,hj⟩ := scanJson_slice hs
  rw [signers_spec hj] at hst
  exact ⟨hne,b,v,t,starts,us,ts,hm,htext,ht,hst,hrest⟩

/-- Every report starts with a read of the named evidence file, whose bytes decode to the reported evidence under the checker's JSON and version 1 rules, and any parsed PDF or fingerprint value is nonempty.
After ordinary arguments with valid numbers, no conflicting document options and no earlier help or empty document value, either spelling of an empty PDF or fingerprint option gives a usage error, exit 2, no standard output and no file or network action, whatever follows.
We trust the shell for the bytes and rely on the node's answers, SHA-256, Keccak-256 and ECDSA to interpret a confirmation. -/
theorem evidenceBytes (i : Inputs) (es : List Event) :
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
        (render err).exit = 2 ∧ (render err).stdout = []) := by
  refine ⟨?_, fun pre pdf joined tail => A7_empty pre pdf joined tail i.now es⟩
  intro e r hr
  obtain ⟨a,b,v,_,ha,hb,ht,he,_⟩ := inputsOfResult hr
  exact ⟨a,b,v,ha,hb,ht,he,A7_nonempty ha⟩

/-- In a report, a missing block, a missing receipt just after a finality query or a malformed answer makes the chain unavailable, with no recorded time and only two outcomes, unavailable (exit 2) or a fingerprint mismatch (exit 1).
The same holds for failed requests, RPC errors, wrong block numbers or receipt hashes and conflicts under the block, receipt, position or replacement rules passed through the history check, which also end the questions there.
We trust the shell for the history and replies, and the node's answers, SHA-256, Keccak-256 and ECDSA for confirmations. -/
theorem providerFailure {i : Inputs} {es : List Event} {e : Evidence} {r : Report}
    (hr : run i es = some (.result e r)) :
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
      unavailable ∧ r.chain.reason = some .providerUnreachable ∧ k + 1 = xs.length) := by
  intro xs unavailable
  obtain ⟨_,_,_,_,_,_,_,_,⟨_,_,_,_,h,hxs⟩,_⟩ := inputsOfResult hr
  rcases hxs with ⟨rfl,rfl⟩ | ⟨hempty,_⟩
  · have result {k : Nat} {q a} (hx : xs[k]? = some (q,a))
        (hu : r.chain.status = .unavailable) : unavailable := by
      have neq : xs.map Prod.fst ≠ [] := by
        intro he
        have : xs = [] := List.map_eq_nil_iff.mp he
        simp [this] at hx
      have hm := (fields h).2.2 neq
      refine ⟨hu,?_,?_⟩
      · cases ht : r.chain.recordedTime with
        | none => rfl
        | some ts => cases hu.symm.trans ((fields h).2.1 ts ht)
      · rw [X7_result]
        rcases unavailable_or_mismatch_of_chain_unavailable r.toResult hm (.inl hu) with ho | ho
        · exact .inl ⟨ho, by rw [ho]; rfl⟩
        · exact .inr ⟨ho, by rw [ho]; rfl⟩
    have pair {k : Nat} {q a} (hx : xs[k]? = some (q,a)) :
        (xs.map Prod.fst)[k]? = some q ∧ (xs.map Prod.snd)[k]? = some a := by
      simp only [List.getElem?_map, hx, Option.map_some, and_self]
    refine ⟨?_,?_,?_,?_⟩
    · intro k tag full d hx hn
      obtain ⟨hu,hw⟩ := missingBlock h (pair hx).1 (pair hx).2 hn
      exact ⟨result hx hu,hw⟩
    · intro j th d hb hx hn
      obtain ⟨hu,hw⟩ := R9d h (pair hx).1 hb (pair hx).2 hn
      exact ⟨result hx hu,hw⟩
    · intro k q d hx hm
      have hq := (pair hx).1
      obtain ⟨hlen,_,_,he,hu,_⟩ := R9b (k := k) (by rw [h]; exact hq) (pair hx).2 hm
      rw [h] at he hlen
      cases he
      exact ⟨result hx hu, by simpa only [SubRun.questions,List.length_map] using hlen⟩
    · intro k seen q reply hx bad
      have hb := (pair hx).2
      have hk := (List.getElem?_eq_some_iff.mp (pair hx).1).choose
      have fails : (checkedAnswer seen q reply).2 = .unreachable ∨
          (checkedAnswer seen q reply).2 = .rpcError := by
        rcases bad with rfl | rfl | ⟨d,rfl,hbad⟩
        · exact .inl rfl
        · exact .inr rfl
        left
        rw [(A1_history seen q d).2]
        · rintro ⟨right,ok⟩
          rcases hbad with hw | ⟨x,old,hx',ho,hbad⟩
          · exact right hw
          obtain ⟨⟨hc,hi⟩,ho'⟩ := ok x hx' old ho
          exact hbad.elim (· hc) (fun m => m.elim (· hi) (· ho'))
      obtain ⟨hlen,_,_,he,hu,hw⟩ := R9a (k := k) (by rw [h]; exact hk)
        (by rcases fails with hf|hf
            · exact .inl (hb.trans (congrArg some hf))
            · exact .inr (hb.trans (congrArg some hf)))
      rw [h] at he hlen
      cases he
      exact ⟨result hx hu,hw,by simpa only [SubRun.questions,List.length_map] using hlen⟩
  · simp [xs,hempty]

end Checker.Guarantees
