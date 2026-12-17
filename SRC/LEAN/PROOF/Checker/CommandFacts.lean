/-
Connect the command to the evidence bytes, file digest and node replies
in its own trace. In particular, run_result_of alone supplies only *some*
document and answers that give the report. For the date we want the last
four questions the command actually asked.

The trace starts at the Lean boundary. Shell.Native is responsible for
the bytes, digest and clock and for passing replies through checkedAnswer.
-/
module

public import PROOF.Checker.ChainRequirements
import all PROOF.Checker.ChainRequirements

set_option autoImplicit false

@[expose] public section

namespace Checker.CommandFacts

open Checker.ChainRequirements Checker.ChainRequirements.Spec

private theorem moveTrace (i : Inputs) (url : List UInt8) (e : Evidence)
    (m : Move VerifyState Report) (es : List Event) (acc : List Question)
    {e' : Evidence} {r : Report}
    (h : runFrom (verifyMove i url e m).1 (verifyMove i url e m).2 es = some (.result e' r)) :
    let xs := exchanges (traceFrom (verifyMove i url e m).1 (verifyMove i url e m).2 es)
    e' = e ∧ ∃ w, drive verifyStep VerifyState.work m (xs.map Prod.snd) acc =
      .done r (acc.reverse ++ xs.map Prod.fst) w := by
  induction es generalizing m acc with
  | nil =>
    cases m <;> simp only [verifyMove, finishWith, runFrom, resultEnding] at h <;> cases h
    simp [verifyMove, finishWith, traceFrom, traceAcc, exchanges, drive]
  | cons ev es ih =>
    cases m with
    | refused => simp [verifyMove, finishWith, runFrom] at h
    | done =>
      simp only [verifyMove, finishWith, runFrom, resultEnding] at h
      cases h
      simp [verifyMove, finishWith, traceFrom, traceAcc, exchanges, drive]
    | ask q v =>
      cases ev <;> simp only [verifyMove, runFrom, step] at h
      all_goals
        obtain ⟨he, w, hw⟩ := ih _ (q :: acc) h
        refine ⟨he, w, ?_⟩
        simpa only [verifyMove, cli_trace_cons, step, exchanges, List.filterMap_cons,
          List.map_cons, drive, List.reverse_cons, List.append_assoc, List.cons_append,
          List.nil_append] using hw

/-- A refused URL cannot give a result. An unreachable URL can make the
command supply its own failure before any network action. -/
def Checked (i : Inputs) (a : Args) (e : Evidence) (doc : Option Document) (r : Report)
    (xs : List (Question × Answer)) : Prop :=
  ∃ st ans qs w, verifyRun e doc st a.back a.ahead i.now ans = .done r qs w ∧
    ((ans = xs.map Prod.snd ∧ qs = xs.map Prod.fst) ∨
      (xs = [] ∧ r.chain.status = .unavailable))

private theorem beginTrace (i : Inputs) (a : Args) (e : Evidence)
    (doc : Option Document) (st : Option (List StatedTime)) (es : List Event)
    {e' : Evidence} {r : Report}
    (h : runFrom (beginVerify i a e doc st).1 (beginVerify i a e doc st).2 es = some (.result e' r)) :
    e' = e ∧ Checked i a e doc r
      (exchanges (traceFrom (beginVerify i a e doc st).1 (beginVerify i a e doc st).2 es)) := by
  unfold beginVerify at h ⊢
  cases hm : verifyStart e doc st a.back a.ahead i.now <;> rw [hm] at h
  · rename_i q v
    dsimp only at h ⊢
    cases hc : rpcClass a.rpc <;> rw [hc] at h
    case refuse => simp [finishWith, runFrom] at h
    case ask =>
      obtain ⟨he,w,hd⟩ := moveTrace i a.rpc e (.ask q v) es [] h
      refine ⟨he, st, _, _, w, ?_, .inl ⟨rfl, rfl⟩⟩
      rw [verifyRun, hm]
      exact hd
    case unreachable =>
      dsimp only at h ⊢
      cases hs : verifyStep v .unreachable <;> simp [hs, finishWith, runFrom] at h
      rename_i _ s
      unfold resultEnding at h
      cases h
      have hv : verifyRun e doc st a.back a.ahead i.now [.unreachable] = .done r [q] s.work := by
        simp [verifyRun, hm, drive, hs]
      obtain ⟨_, _, _, hdone, hu, _⟩ := R9a (k := 0)
        (by rw [hv]; exact Nat.zero_lt_succ _) (.inl rfl)
      rw [hv] at hdone
      cases hdone
      exact ⟨rfl, st, _, _, _, hv, .inr ⟨by simp [finishWith,traceFrom,traceAcc,exchanges], hu⟩⟩
  · simp only [finishWith, runFrom, resultEnding] at h
    rename_i _ s
    cases h
    refine ⟨rfl, st, [], [], s.work, ?_, .inl ?_⟩
    · simp [verifyRun, hm, drive]
    · simp [finishWith, traceFrom, traceAcc, exchanges]
  · simp [finishWith, runFrom] at h

private theorem afterDigest (i : Inputs) (a : Args) (j : JsonDoc) (doc : Option Document)
    (es : List Event) {e : Evidence} {r : Report}
    (h : runFrom (afterDocument i a j doc).1 (afterDocument i a j doc).2 es = some (.result e r)) :
    validateEvidence j = .ok e ∧ Checked i a e doc r
      (exchanges (traceFrom (afterDocument i a j doc).1 (afterDocument i a j doc).2 es)) := by
  have val (sj : Option JsonDoc) (us : List Event)
      (hr : runFrom (validateThen i a j doc sj).1 (validateThen i a j doc sj).2 us =
        some (.result e r)) :
      validateEvidence j = .ok e ∧ Checked i a e doc r
        (exchanges (traceFrom (validateThen i a j doc sj).1 (validateThen i a j doc sj).2 us)) := by
    unfold validateThen at hr ⊢
    cases hv : validateEvidence j with
    | error => simp [hv, finishWith, runFrom] at hr
    | ok ev =>
      rw [hv] at hr
      have beginV (st : Option (List StatedTime))
          (hb : runFrom (beginVerify i a ev doc st).1 (beginVerify i a ev doc st).2 us =
            some (.result e r)) :
          Except.ok (ε := List UInt8) ev = .ok e ∧ Checked i a e doc r
            (exchanges (traceFrom (beginVerify i a ev doc st).1 (beginVerify i a ev doc st).2 us)) := by
        obtain ⟨rfl,hc⟩ := beginTrace i a ev doc st us hb
        exact ⟨rfl,hc⟩
      cases sj <;> cases ht : ev.transaction <;> simp only [ht] at hr ⊢
      all_goals first | exact beginV _ hr | skip
      rename_i js tx
      cases hs : signerStarts js ev.network.chainId tx.sender with
      | error => simp [hs, finishWith, runFrom] at hr
      | ok st =>
        rw [hs] at hr
        exact beginV st hr
  unfold afterDocument at h ⊢
  cases hp : a.signers <;> rw [hp] at h
  case none => exact val none es h
  case some p =>
    by_cases he : p = []
    · simp [he, finishWith, runFrom] at h
    simp only [he, ↓reduceIte] at h ⊢
    cases es with
    | nil => contradiction
    | cons ev es =>
      cases ev with
      | digest | answer => simp [runFrom, step, finishWith] at h
      | file fr =>
        cases fr with
        | failed => simp [runFrom, step, finishWith] at h
        | bytes b =>
          cases hs : scanJson .file b with
          | none => simp [runFrom, step, hs, finishWith] at h
          | some js =>
            cases hn : js.isNull <;> simp only [runFrom, step, hs, hn, Bool.false_eq_true,
              ↓reduceIte, finishWith] at h
            · simpa only [cli_trace_cons, exchanges, List.filterMap_cons, step, hs, hn,
                Bool.false_eq_true, ↓reduceIte] using val (some js) es h
            · cases h

private theorem afterScan (i : Inputs) (a : Args) (j : JsonDoc) (es : List Event)
    {e : Evidence} {r : Report}
    (h : runFrom (afterEvidence i a j).1 (afterEvidence i a j).2 es = some (.result e r)) :
    let xs := traceFrom (afterEvidence i a j).1 (afterEvidence i a j).2 es
    validateEvidence j = .ok e ∧ ∃ doc, Checked i a e doc r (exchanges xs) ∧
      ∀ p, a.pdf = some p → ∃ dg,
        xs[0]? = some (.hashFile p, .digest (.digest dg)) ∧ doc = some ⟨.pdf, dg⟩ := by
  have noPdf (hp : ∀ p, a.pdf = some p → False) :
      let z := afterEvidence i a j
      runFrom z.1 z.2 es = some (.result e r) →
      validateEvidence j = .ok e ∧ ∃ doc, Checked i a e doc r (exchanges (traceFrom z.1 z.2 es)) := by
    have docStep (doc : Option Document) :
        let z := afterDocument i a j doc
        runFrom z.1 z.2 es = some (.result e r) →
        validateEvidence j = .ok e ∧ ∃ d, Checked i a e d r (exchanges (traceFrom z.1 z.2 es)) := by
      intro _ he
      obtain ⟨hv,hc⟩ := afterDigest i a j doc es he
      exact ⟨hv,doc,hc⟩
    simp only [afterEvidence]
    split
    · exact (hp _ (by assumption)).elim
    · repeat' first | exact docStep _ | split | simp [finishWith,runFrom]
  by_cases hp : ∃ p, a.pdf = some p
  · obtain ⟨p,hp⟩ := hp
    simp only [afterEvidence, hp] at h ⊢
    cases es with
    | nil => contradiction
    | cons ev es =>
      cases ev with
      | file | answer => simp [runFrom, step, finishWith] at h
      | digest d =>
        cases d with
        | failed => simp [runFrom, step, finishWith] at h
        | digest dg =>
          obtain ⟨hv,hc⟩ := afterDigest i a j (some ⟨.pdf,dg⟩) es h
          refine ⟨hv, some ⟨.pdf,dg⟩, ?_, ?_⟩
          · simpa only [cli_trace_cons, exchanges, List.filterMap_cons, step] using hc
          · intro path he
            cases he
            exact ⟨dg, by rw [cli_trace_cons]; rfl, rfl⟩
  · obtain ⟨hv,doc,hc⟩ := noPdf (fun p he => hp ⟨p,he⟩) h
    exact ⟨hv,doc,hc,fun p he => (hp ⟨p,he⟩).elim⟩

/-- The actual file and optional PDF behind a result. No file, parsing or
network success is assumed here. -/
theorem inputsOfResult {i : Inputs} {es : List Event} {e : Evidence} {r : Report}
    (h : run i es = some (.result e r)) :
    ∃ a b v doc, parseArgs i.argv = .args a ∧
      (trace i es)[0]? = some (.readFile a.evidence, .file (.bytes b)) ∧
      Text .file b.toList v ∧ evidenceOf v = some e ∧
      Checked i a e doc r (exchanges (trace i es)) ∧
      ∀ p, a.pdf = some p → ∃ dg,
        (trace i es)[1]? = some (.hashFile p, .digest (.digest dg)) ∧ doc = some ⟨.pdf, dg⟩ := by
  unfold run start at h
  cases ha : parseArgs i.argv with
  | usage | help => simp [ha, finishWith, runFrom] at h
  | args a =>
    rw [ha] at h
    cases es with
    | nil => contradiction
    | cons ev es =>
      cases ev with
      | answer | digest => simp [runFrom, step, finishWith] at h
      | file fr =>
        cases fr with
        | failed => simp [runFrom, step, finishWith] at h
        | bytes b =>
          cases hb : scanJson .file b with
          | none => simp [runFrom, step, hb, finishWith] at h
          | some j =>
            simp only [runFrom, step, hb] at h
            obtain ⟨hv,doc,hc,hp⟩ := afterScan i a j es h
            obtain ⟨_,_,_,v,ht,hj⟩ := scanJson_slice hb
            refine ⟨a,b,v,doc,rfl,?_,ht,((evidence_spec hj).1 e).mp hv,?_,?_⟩
            · rw [trace, start, ha, cli_trace_cons]
              rfl
            · simpa only [trace, start, ha, cli_trace_cons, exchanges, List.filterMap_cons,
                step, hb] using hc
            · simpa only [trace, start, ha, cli_trace_cons, step, hb,
                List.getElem?_cons_succ] using hp

/-- A report with a recorded time can only come from validReport's
successful branch. A provisional time has a different field. -/
private theorem verdictTime (k : PackageKind) (loc : Option Chain.Located)
    (v : Chain.Verdict) (fs : Facts) :
    (verdictReport k loc v fs).recordedTime = none := by
  unfold verdictReport
  repeat' split
  all_goals rfl

private theorem timeStatus {e : Evidence} {inc : Inclusion} {st : Option (List StatedTime)}
    {blk : Chain.Block} {fs : Facts} {c : ChainReport} {ts : Moment}
    (h : validReport e inc st blk fs = some c) (ht : c.recordedTime = some ts) :
    c.status = .valid := by
  simp only [validReport] at h
  repeat' split at h
  all_goals cases h
  all_goals first | rfl | contradiction

/-- The comparison, the recorded time and the commitment apply to the
same report, even if the check failed before it asked a question. -/
theorem fields {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {r : Report}
    {qs : List Question} {w : Nat}
    (h : verifyRun e doc st back ahead now ans = .done r qs w) :
    r.document = doc.map (fun d => ⟨d.kind, decide (d.digest = e.documentSha256)⟩) ∧
    (∀ ts, r.chain.recordedTime = some ts → r.chain.status = .valid) ∧
    (qs ≠ [] → r.commitment.matched = true) := by
  rw [machine_verify] at h
  simp only [verifyOf, freshStage] at h
  repeat' split at h
  all_goals cases h
  all_goals
    refine ⟨rfl, ?_, ?_⟩
    · intro ts ht
      first
      | contradiction
      | exact timeStatus (by assumption) ht
      | simp only [reportOf, verdictTime] at ht; contradiction
    · intro hn
      first
      | exact (hn rfl).elim
      | have hm : ¬ matchesB e = false := by assumption
        simpa [reportOf] using hm

/-- A malformed or wrong-length fingerprint stops the command after the
evidence read, before any signer read or provider request. -/
theorem invalidDigestUsage {i : Inputs} {a : Args} {b : ByteArray} {j : JsonDoc}
    {t : List UInt8} (es : List Event)
    (ha : parseArgs i.argv = .args a) (hn : a.pdf = none) (ht : a.sha256 = some t)
    (hb : scanJson .file b = some j) (hd : digestOfText t = none) :
    let events := Event.file (.bytes b) :: es
    run i events = some (.usage invalidDigest) ∧
    trace i events = [(.readFile a.evidence, .file (.bytes b))] ∧
    (render (.usage invalidDigest)).exit = 2 := by
  simp only [run, trace, start, ha, runFrom, traceFrom, traceAcc, step, hb,
    afterEvidence, hn, ht, hd, finishWith]
  repeat' constructor

/-- Tie the comparison to the bytes decoded from the command line.
In particular, those bytes are a complete SHA-256 fingerprint. -/
theorem digestOfReport {i : Inputs} {es : List Event} {e : Evidence}
    {r : Report} {a : Args} {t : List UInt8}
    (ha : parseArgs i.argv = .args a) (hn : a.pdf = none)
    (ht : a.sha256 = some t) (hr : run i es = some (.result e r)) :
    ∃ dg, digestOfText t = some dg ∧ dg.length = 32 ∧
      (outcome r.toResult = .mismatch ↔ dg ≠ e.documentSha256) := by
  unfold run start at hr
  rw [ha] at hr
  cases es with
  | nil => contradiction
  | cons ev es =>
    cases ev with
    | answer | digest => simp [runFrom, step, finishWith] at hr
    | file fr =>
      cases fr with
      | failed => simp [runFrom, step, finishWith] at hr
      | bytes b =>
        cases hb : scanJson .file b with
        | none => simp [runFrom, step, hb, finishWith] at hr
        | some j =>
          simp only [runFrom, step, hb, afterEvidence, hn, ht] at hr
          cases hd : digestOfText t with
          | none => simp [hd, finishWith, runFrom] at hr
          | some dg =>
            simp only [hd] at hr
            obtain ⟨_,_,_,_,_,hv,_⟩ :=
              afterDigest i a j (some ⟨.digest, dg⟩) es hr
            have hh := (fields hv).1
            refine ⟨dg,rfl,digestOfText_length hd,?_⟩
            rw [outcome_eq_mismatch_iff]
            simp [Report.toResult, hh]

/-- A result exits with code zero exactly for the three confirmation
outcomes. This does not apply to help. -/
theorem success (e : Evidence) (r : Report) :
    Confirmed (outcome r.toResult) ↔ (render (.result e r)).exit = 0 := by
  rw [X7_result]
  cases outcome r.toResult <;> simp [Confirmed, exitOf]

/-- Unpack the commitment test, whose definition is private to the contract module. -/
theorem commitmentValue {e : Evidence} (h : Matches e) :
    commitment e.documentSha256 e.opening = .ok e.commitment := h

theorem validOfConfirmation {e : Evidence} {r : Report} (hc : Confirmed (outcome r.toResult)) :
    r.chain.status = .valid :=
  ((X42_confirmation e r).mp ((success e r).mp hc)).2.1

open Checker.Chain

/- A missing block can be followed by more questions. In the final
four exchanges, follow the missing value all the way to the verdict. -/
private theorem lastGap {s : FreshState} {b : Head} {rc : Option Receipt}
    {blk : Option Block} {tail : List Answer} {acc qs : List Question} {w : Nat}
    {x : FreshEnd} (hs : s.stage = .after b rc blk) (gap : b = none ∨ blk = none)
    (h : drive freshStep FreshState.work (.ask (.block .finalized false) s) tail acc =
      .done x qs w) :
    x = .verdict ⟨.unavailable, .providerUnreachable⟩ := by
  cases tail with
  | nil => contradiction
  | cons a as =>
    cases a with
    | result d =>
      cases hb : readBlock d <;> simp only [drive, freshStep, hs, hb, freshFailed] at h
      all_goals cases h
      all_goals first | rfl | exact (A9_priority _ _ _ _ _).1 (gap.imp_right Or.inr)
    | _ => simp only [drive, freshStep, hs, freshFailed] at h; cases h; rfl

private theorem beforeGap {s : FreshState} {rc : Option Receipt}
    {tail : List Answer} {n : Nat} {acc qs : List Question} {w : Nat}
    {x : FreshEnd} (hs : s.stage = .block none rc)
    (h : drive freshStep FreshState.work (.ask (.block (.num n) false) s) tail acc =
      .done x qs w) :
    x = .verdict ⟨.unavailable, .providerUnreachable⟩ := by
  cases tail with
  | nil => contradiction
  | cons a as =>
    cases a with
    | result d =>
      cases hb : readBlock d <;> simp only [drive, freshStep, hs, hb, freshFailed] at h
      all_goals first | (cases h; rfl) | exact lastGap rfl (.inl rfl) h
    | _ => simp only [drive, freshStep, hs, freshFailed] at h; cases h; rfl

private theorem missingFresh {env : FreshEnv} {ans : List Answer}
    {x : FreshEnd} {qs : List Question} {w k : Nat} {d : JsonDoc} {tag : BlockTag} {full : Bool}
    (h : freshCheckRun env ans = .done x qs w)
    (hq : qs[k]? = some (.block tag full)) (ha : ans[k]? = some (.result d))
    (hn : readBlock d = .absent) :
    x = .verdict ⟨.unavailable, .providerUnreachable⟩ := by
  have hj : (freshCheckRun env ans).questions[k]? = some (.block tag full) := by rw [h]; exact hq
  obtain ⟨pre,s,_,hs,he⟩ := r9_fresh_position hj ha
  rw [he] at h
  cases ht : s.stage <;> simp [ht] at hs
  · rename_i _ i
    cases hi : i.stage <;> simp [hi] at hs
    simp only [freshStep, ht, identityStep, hi, hn, Move.within, freshAfterIdentity, drive] at h
    cases h; rfl
  · simp only [freshStep, ht, hn, headFacts] at h
    generalize ans.drop (k+1) = tail at h
    cases tail with
    | nil => contradiction
    | cons a as =>
      cases a with
      | result doc =>
        cases hr : readReceipt doc <;> simp only [drive, freshStep, hr, freshFailed] at h
        all_goals first | (cases h; rfl) | exact beforeGap rfl h
      | _ => simp only [drive, freshStep, freshFailed] at h; cases h; rfl
  · simp only [freshStep, ht, hn, optBlock] at h
    exact lastGap rfl (.inr rfl) h
  · simp only [freshStep, ht, hn, headFacts, drive] at h
    cases h
    exact (A9_priority _ _ _ _ _).1 (.inr (.inl rfl))

private theorem missingIdentity {cid : Nat} {g : Option (List UInt8)} {ans : List Answer}
    {k : Nat} {tag : BlockTag} {full : Bool} {d : JsonDoc}
    (hq : (identityRun cid g ans).questions[k]? = some (.block tag full))
    (ha : ans[k]? = some (.result d)) (hn : readBlock d = .absent) :
    ∃ w, identityRun cid g ans = .done (.failed .unreachable) (identityRun cid g ans).questions w := by
  unfold identityRun at hq ⊢
  obtain ⟨pre,s,hk,hs,hr⟩ := r9_position hq ha (fun _ t u => t = match u.stage with
    | .chainId => .chainId
    | .genesis => .block (.num 0) false)
    (by intro t u h; cases h; rfl)
    (by
      intro _ _ u b t v _ h
      unfold identityStep at h
      repeat' split at h
      all_goals cases h
      rfl)
  cases ht : s.stage <;> simp [ht] at hs
  simp only [identityStep, ht, hn] at hr
  exact (r9_stop hk hr).2

/-- Every block requested by a completed check is required. This includes
both identity checks, location, full search blocks and both finality checks. -/
theorem missingBlock {e : Evidence} {doc : Option Document} {st : Option (List StatedTime)}
    {back ahead : Nat} {now : Moment} {ans : List Answer} {k : Nat}
    {tag : BlockTag} {full : Bool} {d : JsonDoc} {r : Report} {qs : List Question} {w : Nat}
    (h : verifyRun e doc st back ahead now ans = .done r qs w)
    (hq : qs[k]? = some (.block tag full)) (ha : ans[k]? = some (.result d))
    (hn : Holds d .null) :
    r.chain.status = .unavailable ∧ r.chain.reason = some .providerUnreachable := by
  have hb : readBlock d = .absent := (X14_class hn).1.mpr rfl
  have hf : readFullBlock d = .absent := (X14_class hn).2.2.1.mpr rfl
  let q := Question.block tag full
  let P := fun (z : VRun) => z = .done r qs w →
    r.chain.status = .unavailable ∧ r.chain.reason = some .providerUnreachable
  suffices P (verifyRun e doc st back ahead now ans) from this h
  have drop (ps : List Question) (hle : ps.length ≤ k) :
      (ans.drop ps.length)[k - ps.length]? = some (.result d) := by
    rw [List.getElem?_drop, Nat.add_sub_of_le hle, ha]
  have fresh (inc loc env fs) (ps : List Question) (u : Nat) (skip : ps[k]? ≠ some q) :
      P (freshStage e inc st loc env fs ps u ans doc) := by
    intro hr
    unfold freshStage at hr
    generalize hz : freshCheckRun env (ans.drop ps.length) = z at hr
    cases z with
    | done x ts v =>
      have hj : (ps ++ ts)[k]? = some q := by
        cases x <;> dsimp only at hr
        all_goals try split at hr
        all_goals cases hr <;> exact hq
      have hl : ps.length ≤ k :=
        Nat.le_of_not_gt fun lt => skip (by rwa [List.getElem?_append_left lt] at hj)
      rw [List.getElem?_append_right hl] at hj
      rw [missingFresh hz hj (drop ps hl) hb] at hr
      cases hr
      cases loc <;> exact ⟨rfl,rfl⟩
    | _ => contradiction
  have locate (inc : Inclusion) (cid : Nat) (s20 pl : List UInt8) (fs : Facts)
      (ps : List Question) (w : Nat) (env : LocateEnv) (hn : ps[k]? ≠ some q) :
      P (match locateRun env (ans.drop ps.length) with
        | .starved ts u => .starved (ps ++ ts) (w + u)
        | .refused why ts u => .refused why (ps ++ ts) (w + u)
        | .done (.verdict v) ts u => .done (reportOf e doc (verdictReport e.kind none v fs)) (ps ++ ts) (w + u)
        | .done (.found l) ts u =>
          freshStage e inc st (some l) (freshEnvOf e cid s20 pl l.raw l.txHash l.number l.blockHash l.index)
            ⟨cid, l.txHash, l.number, l.blockHash, now, some (l.time * 1000000)⟩ (ps ++ ts) (w + u) ans doc) := by
    by_cases hj : (ps ++ (locateRun env (ans.drop ps.length)).questions)[k]? = some q
    · have hle : ps.length ≤ k := Nat.le_of_not_gt fun h => hn (by rwa [List.getElem?_append_left h] at hj)
      rw [List.getElem?_append_right hle] at hj
      have gap : ((∃ t, q = .block t false) ∧ readBlock d = .absent) ∨
          (∃ n, q = .block (.num n) true ∧ readFullBlock d = .absent) := by
        unfold q
        cases full with
        | false => exact .inl ⟨⟨_,rfl⟩,hb⟩
        | true =>
          cases tag with
          | num => exact .inr ⟨_,rfl,hf⟩
          | finalized =>
            have hmem := List.mem_of_getElem? hj
            exact absurd hmem (by
              have all := locate_questions env (ans.drop ps.length)
                (fun t => t ≠ .block .finalized true)
                (by simp) (by simp) (by simp) (by simp)
              exact fun hm => all _ hm rfl)
      obtain ⟨_,he,_⟩ := R9_null_locate hj (drop ps hle) gap
      rw [he]
      intro hr
      cases hr
      exact ⟨rfl,rfl⟩
    generalize locateRun env (ans.drop ps.length) = z at hj ⊢
    cases z with
    | done x ts u =>
      cases x with
      | found l => exact fresh _ _ _ _ _ _ hj
      | verdict => intro hr; cases hr <;> exact (hj hq).elim
    | _ => intro hr; cases hr <;> exact (hj hq).elim
  rw [machine_verify]
  unfold verifyOf
  rcases e.transaction with _ | t
  · (intro hr; cases hr <;> simp at hq)
  rcases e.inclusion with _ | inc
  · (intro hr; cases hr <;> simp at hq)
  dsimp only
  split
  · (intro hr; cases hr <;> simp at hq)
  split
  · (intro hr; cases hr <;> simp at hq)
  split <;> try solve | (intro hr; cases hr <;> simp at hq)
  rename_i cid raw n i _ _ _ _
  rcases senderBytes t with _ | s20
  · (intro hr; cases hr <;> simp at hq)
  rcases payload e.commitment with _ | pl
  · (intro hr; cases hr <;> simp at hq)
  dsimp only
  by_cases hi : (identityRun cid e.network.genesisHash ans).questions[k]? = some q
  · obtain ⟨_,he⟩ := missingIdentity hi ha hb
    rw [he]
    intro hr; cases hr; exact ⟨rfl,rfl⟩
  generalize identityRun cid e.network.genesisHash ans = z at hi ⊢
  cases z with
  | done x ps w =>
    cases x with
    | pass =>
      change ps[k]? ≠ some q at hi
      dsimp only
      split
      · split
        · intro hr; cases hr <;> exact (hi hq).elim
        rcases optAll (e.otherAttempts.map hexBytes) with _ | others
        · intro hr; cases hr <;> exact (hi hq).elim
        exact locate inc cid s20 pl _ ps w _ hi
      · exact fresh _ _ _ _ _ _ hi
    | _ => intro hr; cases hr <;> exact (hi hq).elim
  | _ => intro hr; cases hr <;> exact (hi hq).elim

end Checker.CommandFacts
