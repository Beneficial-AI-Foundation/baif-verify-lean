module

public import CODE.Checker.Types
public import CODE.Checker.Outcome

public section

namespace Checker

/-! ## `outcome`: for each of the ten outcomes, exactly when it is the answer

The order is the order of the tests in the function (protocol.py, lines 212-226). -/

/-- `mismatch`: exactly when a document was checked and it differs. Nothing else is read: not
the commitment, not the chain result, not `evidenceReady`. (protocol.py, lines 212-213) -/
theorem outcome_eq_mismatch_iff (r : VerificationResult) :
    outcome r = .mismatch ↔ ∃ d, r.document = some d ∧ d.digestMatches = false := by
  obtain ⟨doc, ⟨m⟩, ⟨s, f⟩, e⟩ := r
  rcases doc with _ | ⟨k, dm⟩ <;> cases m <;> cases s <;> cases f <;> cases e <;>
    (try cases k) <;> (try cases dm) <;> simp [outcome, documentDiffers]

/-- `invalid`: exactly when no checked document differs, and the commitment does not match or
the chain status is `invalid`. (protocol.py, lines 214-215) -/
theorem outcome_eq_invalid_iff (r : VerificationResult) :
    outcome r = .invalid ↔
      (∀ d, r.document = some d → d.digestMatches = true) ∧
      (r.commitment.matched = false ∨ r.chain.status = .invalid) := by
  obtain ⟨doc, ⟨m⟩, ⟨s, f⟩, e⟩ := r
  rcases doc with _ | ⟨k, dm⟩ <;> cases m <;> cases s <;> cases f <;> cases e <;>
    (try cases k) <;> (try cases dm) <;> simp [outcome, documentDiffers]

/-- `unavailable`: exactly when no checked document differs, the commitment matches, and the
chain status is `unavailable` or `not_checked`. (protocol.py, lines 216-217) -/
theorem outcome_eq_unavailable_iff (r : VerificationResult) :
    outcome r = .unavailable ↔
      (∀ d, r.document = some d → d.digestMatches = true) ∧ r.commitment.matched = true ∧
      (r.chain.status = .unavailable ∨ r.chain.status = .notChecked) := by
  obtain ⟨doc, ⟨m⟩, ⟨s, f⟩, e⟩ := r
  rcases doc with _ | ⟨k, dm⟩ <;> cases m <;> cases s <;> cases f <;> cases e <;>
    (try cases k) <;> (try cases dm) <;> simp [outcome, documentDiffers]

/-- `completing`: exactly when no checked document differs, the commitment matches, the
finality is `finalized`, and the chain status is `pending`, or it is `valid` and the evidence
is not ready. (protocol.py, lines 218-220) -/
theorem outcome_eq_completing_iff (r : VerificationResult) :
    outcome r = .completing ↔
      (∀ d, r.document = some d → d.digestMatches = true) ∧ r.commitment.matched = true ∧
      r.chain.finality = .finalized ∧
      (r.chain.status = .pending ∨ (r.chain.status = .valid ∧ r.evidenceReady = false)) := by
  obtain ⟨doc, ⟨m⟩, ⟨s, f⟩, e⟩ := r
  rcases doc with _ | ⟨k, dm⟩ <;> cases m <;> cases s <;> cases f <;> cases e <;>
    (try cases k) <;> (try cases dm) <;> simp [outcome, documentDiffers]

/-- `confirmed_no_file`: exactly when no document was checked, the commitment matches, the
chain status is `valid`, the finality is `finalized` and the evidence is ready.
(protocol.py, lines 218-222) -/
theorem outcome_eq_confirmedNoFile_iff (r : VerificationResult) :
    outcome r = .confirmedNoFile ↔
      r.document = none ∧ r.commitment.matched = true ∧ r.chain.status = .valid ∧
      r.chain.finality = .finalized ∧ r.evidenceReady = true := by
  obtain ⟨doc, ⟨m⟩, ⟨s, f⟩, e⟩ := r
  rcases doc with _ | ⟨k, dm⟩ <;> cases m <;> cases s <;> cases f <;> cases e <;>
    (try cases k) <;> (try cases dm) <;> simp [outcome, documentDiffers]

/-- `pdf_confirmed`: exactly when the checked document is a PDF that matches, the commitment
matches, the chain status is `valid`, the finality is `finalized` and the evidence is ready.
(protocol.py, lines 218-223) -/
theorem outcome_eq_pdfConfirmed_iff (r : VerificationResult) :
    outcome r = .pdfConfirmed ↔
      r.document = some { inputKind := .pdf, digestMatches := true } ∧
      r.commitment.matched = true ∧ r.chain.status = .valid ∧
      r.chain.finality = .finalized ∧ r.evidenceReady = true := by
  obtain ⟨doc, ⟨m⟩, ⟨s, f⟩, e⟩ := r
  rcases doc with _ | ⟨k, dm⟩ <;> cases m <;> cases s <;> cases f <;> cases e <;>
    (try cases k) <;> (try cases dm) <;> simp [outcome, documentDiffers]

/-- `digest_confirmed`: exactly when the checked document is a fingerprint that matches, the
commitment matches, the chain status is `valid`, the finality is `finalized` and the evidence
is ready. (protocol.py, lines 218-223) -/
theorem outcome_eq_digestConfirmed_iff (r : VerificationResult) :
    outcome r = .digestConfirmed ↔
      r.document = some { inputKind := .digest, digestMatches := true } ∧
      r.commitment.matched = true ∧ r.chain.status = .valid ∧
      r.chain.finality = .finalized ∧ r.evidenceReady = true := by
  obtain ⟨doc, ⟨m⟩, ⟨s, f⟩, e⟩ := r
  rcases doc with _ | ⟨k, dm⟩ <;> cases m <;> cases s <;> cases f <;> cases e <;>
    (try cases k) <;> (try cases dm) <;> simp [outcome, documentDiffers]

/-- `match_pending`: exactly when a document was checked and matches, the commitment matches,
the chain status is `valid` or `pending`, and the finality is `included`.
(protocol.py, lines 224-225) -/
theorem outcome_eq_matchPending_iff (r : VerificationResult) :
    outcome r = .matchPending ↔
      (∃ d, r.document = some d ∧ d.digestMatches = true) ∧ r.commitment.matched = true ∧
      (r.chain.status = .valid ∨ r.chain.status = .pending) ∧ r.chain.finality = .included := by
  obtain ⟨doc, ⟨m⟩, ⟨s, f⟩, e⟩ := r
  rcases doc with _ | ⟨k, dm⟩ <;> cases m <;> cases s <;> cases f <;> cases e <;>
    (try cases k) <;> (try cases dm) <;> simp [outcome, documentDiffers]

/-- `pending`: exactly when no document was checked, the commitment matches, the chain status
is `valid` or `pending`, and the finality is `included`. (protocol.py, lines 224-225) -/
theorem outcome_eq_pending_iff (r : VerificationResult) :
    outcome r = .pending ↔
      r.document = none ∧ r.commitment.matched = true ∧
      (r.chain.status = .valid ∨ r.chain.status = .pending) ∧ r.chain.finality = .included := by
  obtain ⟨doc, ⟨m⟩, ⟨s, f⟩, e⟩ := r
  rcases doc with _ | ⟨k, dm⟩ <;> cases m <;> cases s <;> cases f <;> cases e <;>
    (try cases k) <;> (try cases dm) <;> simp [outcome, documentDiffers]

/-- `processing`: exactly when no checked document differs, the commitment matches, the chain
status is `valid` or `pending`, and the finality is `none` (no inclusion established).
(protocol.py, line 226) -/
theorem outcome_eq_processing_iff (r : VerificationResult) :
    outcome r = .processing ↔
      (∀ d, r.document = some d → d.digestMatches = true) ∧ r.commitment.matched = true ∧
      (r.chain.status = .valid ∨ r.chain.status = .pending) ∧ r.chain.finality = .noInclusion := by
  obtain ⟨doc, ⟨m⟩, ⟨s, f⟩, e⟩ := r
  rcases doc with _ | ⟨k, dm⟩ <;> cases m <;> cases s <;> cases f <;> cases e <;>
    (try cases k) <;> (try cases dm) <;> simp [outcome, documentDiffers]

/-- `outcome` gives `pdf_confirmed` or `digest_confirmed` only when a document was checked and
matches, the commitment matches, the chain status is `valid`, the finality is `finalized` and
the evidence is ready. -/
theorem document_confirmed_only_when (r : VerificationResult)
    (h : outcome r = .pdfConfirmed ∨ outcome r = .digestConfirmed) :
    (∃ d, r.document = some d ∧ d.digestMatches = true) ∧ r.commitment.matched = true ∧
      r.chain.status = .valid ∧ r.chain.finality = .finalized ∧ r.evidenceReady = true := by
  rcases h with h | h
  · obtain ⟨hd, rest⟩ := (outcome_eq_pdfConfirmed_iff r).mp h
    exact ⟨⟨_, hd, rfl⟩, rest⟩
  · obtain ⟨hd, rest⟩ := (outcome_eq_digestConfirmed_iff r).mp h
    exact ⟨⟨_, hd, rfl⟩, rest⟩

/-- `outcome` gives `confirmed_no_file` only when no document was checked, the commitment
matches, the chain status is `valid`, the finality is `finalized` and the evidence is ready. -/
theorem confirmedNoFile_only_when (r : VerificationResult) (h : outcome r = .confirmedNoFile) :
    r.document = none ∧ r.commitment.matched = true ∧ r.chain.status = .valid ∧
      r.chain.finality = .finalized ∧ r.evidenceReady = true :=
  (outcome_eq_confirmedNoFile_iff r).mp h

/-- A checked document that differs gives `mismatch`, whatever the commitment, the chain
result and `evidenceReady` are. -/
theorem mismatch_of_document_differs (r : VerificationResult) (d : DocumentResult)
    (hd : r.document = some d) (hm : d.digestMatches = false) : outcome r = .mismatch :=
  (outcome_eq_mismatch_iff r).mpr ⟨d, hd, hm⟩

/-- Each of the three confirmed outcomes needs the commitment to match, the chain status
`valid`, the finality `finalized` and the evidence ready. The three are the ones for which the
independent checker exits with 0 (independent.py, lines 37 and 194). -/
theorem confirmed_only_when (r : VerificationResult)
    (h : outcome r = .pdfConfirmed ∨ outcome r = .digestConfirmed ∨ outcome r = .confirmedNoFile) :
    r.commitment.matched = true ∧ r.chain.status = .valid ∧ r.chain.finality = .finalized ∧
      r.evidenceReady = true := by
  rcases h with h | h | h
  · exact ((outcome_eq_pdfConfirmed_iff r).mp h).2
  · exact ((outcome_eq_digestConfirmed_iff r).mp h).2
  · exact ((outcome_eq_confirmedNoFile_iff r).mp h).2

/-- When the evidence is not ready, `outcome` is none of the three confirmed outcomes. -/
theorem not_confirmed_of_not_evidenceReady (r : VerificationResult) (h : r.evidenceReady = false) :
    outcome r ≠ .pdfConfirmed ∧ outcome r ≠ .digestConfirmed ∧ outcome r ≠ .confirmedNoFile := by
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · have := (confirmed_only_when r (.inl hc)).2.2.2
    rw [h] at this; exact Bool.noConfusion this
  · have := (confirmed_only_when r (.inr (.inl hc))).2.2.2
    rw [h] at this; exact Bool.noConfusion this
  · have := (confirmed_only_when r (.inr (.inr hc))).2.2.2
    rw [h] at this; exact Bool.noConfusion this

/-! ## Sentences that the repository states elsewhere about `outcome`

Each follows from the ten theorems at the top. -/

/-- `invalid` is given only for a concrete failure: the commitment does not match, or the
chain status is `invalid`. -/
theorem invalid_only_when (r : VerificationResult) (h : outcome r = .invalid) :
    r.commitment.matched = false ∨ r.chain.status = .invalid :=
  ((outcome_eq_invalid_iff r).mp h).2

/-- A chain check that could not be completed is never presented as a failure of the evidence,
nor as a confirmation: when the commitment matches and the chain status is `unavailable` or
`not_checked`, the outcome is `unavailable`, or `mismatch` for a checked document that differs. -/
theorem unavailable_or_mismatch_of_chain_unavailable (r : VerificationResult)
    (hm : r.commitment.matched = true)
    (hs : r.chain.status = .unavailable ∨ r.chain.status = .notChecked) :
    outcome r = .unavailable ∨ outcome r = .mismatch := by
  cases hdoc : documentDiffers r.document with
  | true =>
    right
    refine (outcome_eq_mismatch_iff r).mpr ?_
    cases hd : r.document with
    | none => simp [hd, documentDiffers] at hdoc
    | some d => exact ⟨d, rfl, by simpa [hd, documentDiffers] using hdoc⟩
  | false =>
    left
    refine (outcome_eq_unavailable_iff r).mpr ⟨fun d hd => ?_, hm, hs⟩
    simpa [hd, documentDiffers] using hdoc

/-- Whenever the outcome is not `mismatch`, a document that was checked matches. This is what
lets the page say "This PDF matches" beside a pending, processing or unavailable result. -/
theorem document_matches_of_not_mismatch (r : VerificationResult) (h : outcome r ≠ .mismatch)
    (d : DocumentResult) (hd : r.document = some d) : d.digestMatches = true := by
  cases hm : d.digestMatches with
  | true => rfl
  | false => exact absurd (mismatch_of_document_differs r d hd hm) h

/-- A fingerprint never gives `pdf_confirmed`: the result for a fingerprint does not claim
that a PDF was examined. -/
theorem not_pdfConfirmed_of_fingerprint (r : VerificationResult) (d : DocumentResult)
    (hd : r.document = some d) (hk : d.inputKind = .digest) : outcome r ≠ .pdfConfirmed := by
  intro h
  have hdoc := ((outcome_eq_pdfConfirmed_iff r).mp h).1
  rw [hd] at hdoc
  simp only [Option.some.injEq] at hdoc
  rw [hdoc] at hk
  exact InputKind.noConfusion hk

/-- A receipt of kind `evidence` passes the rule exactly when the transaction, the inclusion
and the finality are all there. (protocol.py, lines 137-140) -/
theorem kindMatchesContent_evidence_iff (t i f : Bool) :
    kindMatchesContent .evidence t i f = true ↔ (t = true ∧ i = true ∧ f = true) := by
  cases t <;> cases i <;> cases f <;> simp [kindMatchesContent]

/-- A receipt of kind `evidence_before_finality` passes the rule exactly when the transaction
and the inclusion are there and the finality is not. (protocol.py, lines 137-142) -/
theorem kindMatchesContent_evidenceBeforeFinality_iff (t i f : Bool) :
    kindMatchesContent .evidenceBeforeFinality t i f = true ↔ (t = true ∧ i = true ∧ f = false) := by
  cases t <;> cases i <;> cases f <;> simp [kindMatchesContent]

/-- A receipt of kind `pending_record_backup` passes the rule exactly when at least one of the
transaction, the inclusion and the finality is missing. Which one does not matter: a backup
with the transaction and the inclusion passes, and so does one with a finality and no
transaction. (protocol.py, lines 137-140) -/
theorem kindMatchesContent_pendingRecordBackup_iff (t i f : Bool) :
    kindMatchesContent .pendingRecordBackup t i f = true ↔ (t = false ∨ i = false ∨ f = false) := by
  cases t <;> cases i <;> cases f <;> simp [kindMatchesContent]

/-- A receipt that passes the rule is `evidence` exactly when the transaction, the inclusion
and the finality are all there. -/
theorem evidence_iff_complete (k : PackageKind) (t i f : Bool)
    (h : kindMatchesContent k t i f = true) :
    k = .evidence ↔ (t = true ∧ i = true ∧ f = true) := by
  cases k <;> cases t <;> cases i <;> cases f <;> simp [kindMatchesContent] at h ⊢

/-- A receipt that passes the rule and is `evidence_before_finality` has the transaction and
the inclusion and no finality. The converse does not hold: a `pending_record_backup` with the
transaction and the inclusion and no finality passes the rule too
(`kindMatchesContent_pendingRecordBackup_iff`). -/
theorem evidenceBeforeFinality_only_when (t i f : Bool)
    (h : kindMatchesContent .evidenceBeforeFinality t i f = true) :
    t = true ∧ i = true ∧ f = false :=
  (kindMatchesContent_evidenceBeforeFinality_iff t i f).mp h

/-- A receipt that passes the rule and has the transaction and the inclusion and no finality
is `evidence_before_finality` or `pending_record_backup`: the rule does not tell the two
apart. -/
theorem kind_of_transaction_inclusion_no_finality (k : PackageKind)
    (h : kindMatchesContent k true true false = true) :
    k = .evidenceBeforeFinality ∨ k = .pendingRecordBackup := by
  cases k <;> simp [kindMatchesContent] at h ⊢

end Checker

/- The two finite tables record the reference results. The proofs cover every
input to these functions. The source of the tables is trusted. -/
namespace Checker.OutcomeExamples

def pythonOutcome : VerificationResult → Outcome
  | ⟨none, ⟨true⟩, ⟨.valid, .noInclusion⟩, true⟩ => .processing
  | ⟨none, ⟨true⟩, ⟨.valid, .noInclusion⟩, false⟩ => .processing
  | ⟨none, ⟨true⟩, ⟨.valid, .included⟩, true⟩ => .pending
  | ⟨none, ⟨true⟩, ⟨.valid, .included⟩, false⟩ => .pending
  | ⟨none, ⟨true⟩, ⟨.valid, .finalized⟩, true⟩ => .confirmedNoFile
  | ⟨none, ⟨true⟩, ⟨.valid, .finalized⟩, false⟩ => .completing
  | ⟨none, ⟨true⟩, ⟨.invalid, .noInclusion⟩, true⟩ => .invalid
  | ⟨none, ⟨true⟩, ⟨.invalid, .noInclusion⟩, false⟩ => .invalid
  | ⟨none, ⟨true⟩, ⟨.invalid, .included⟩, true⟩ => .invalid
  | ⟨none, ⟨true⟩, ⟨.invalid, .included⟩, false⟩ => .invalid
  | ⟨none, ⟨true⟩, ⟨.invalid, .finalized⟩, true⟩ => .invalid
  | ⟨none, ⟨true⟩, ⟨.invalid, .finalized⟩, false⟩ => .invalid
  | ⟨none, ⟨true⟩, ⟨.pending, .noInclusion⟩, true⟩ => .processing
  | ⟨none, ⟨true⟩, ⟨.pending, .noInclusion⟩, false⟩ => .processing
  | ⟨none, ⟨true⟩, ⟨.pending, .included⟩, true⟩ => .pending
  | ⟨none, ⟨true⟩, ⟨.pending, .included⟩, false⟩ => .pending
  | ⟨none, ⟨true⟩, ⟨.pending, .finalized⟩, true⟩ => .completing
  | ⟨none, ⟨true⟩, ⟨.pending, .finalized⟩, false⟩ => .completing
  | ⟨none, ⟨true⟩, ⟨.unavailable, .noInclusion⟩, true⟩ => .unavailable
  | ⟨none, ⟨true⟩, ⟨.unavailable, .noInclusion⟩, false⟩ => .unavailable
  | ⟨none, ⟨true⟩, ⟨.unavailable, .included⟩, true⟩ => .unavailable
  | ⟨none, ⟨true⟩, ⟨.unavailable, .included⟩, false⟩ => .unavailable
  | ⟨none, ⟨true⟩, ⟨.unavailable, .finalized⟩, true⟩ => .unavailable
  | ⟨none, ⟨true⟩, ⟨.unavailable, .finalized⟩, false⟩ => .unavailable
  | ⟨none, ⟨true⟩, ⟨.notChecked, .noInclusion⟩, true⟩ => .unavailable
  | ⟨none, ⟨true⟩, ⟨.notChecked, .noInclusion⟩, false⟩ => .unavailable
  | ⟨none, ⟨true⟩, ⟨.notChecked, .included⟩, true⟩ => .unavailable
  | ⟨none, ⟨true⟩, ⟨.notChecked, .included⟩, false⟩ => .unavailable
  | ⟨none, ⟨true⟩, ⟨.notChecked, .finalized⟩, true⟩ => .unavailable
  | ⟨none, ⟨true⟩, ⟨.notChecked, .finalized⟩, false⟩ => .unavailable
  | ⟨none, ⟨false⟩, ⟨.valid, .noInclusion⟩, true⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.valid, .noInclusion⟩, false⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.valid, .included⟩, true⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.valid, .included⟩, false⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.valid, .finalized⟩, true⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.valid, .finalized⟩, false⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.invalid, .noInclusion⟩, true⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.invalid, .noInclusion⟩, false⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.invalid, .included⟩, true⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.invalid, .included⟩, false⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.invalid, .finalized⟩, true⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.invalid, .finalized⟩, false⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.pending, .noInclusion⟩, true⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.pending, .noInclusion⟩, false⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.pending, .included⟩, true⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.pending, .included⟩, false⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.pending, .finalized⟩, true⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.pending, .finalized⟩, false⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.unavailable, .noInclusion⟩, true⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.unavailable, .noInclusion⟩, false⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.unavailable, .included⟩, true⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.unavailable, .included⟩, false⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.unavailable, .finalized⟩, true⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.unavailable, .finalized⟩, false⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.notChecked, .noInclusion⟩, true⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.notChecked, .noInclusion⟩, false⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.notChecked, .included⟩, true⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.notChecked, .included⟩, false⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.notChecked, .finalized⟩, true⟩ => .invalid
  | ⟨none, ⟨false⟩, ⟨.notChecked, .finalized⟩, false⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.valid, .noInclusion⟩, true⟩ => .processing
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.valid, .noInclusion⟩, false⟩ => .processing
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.valid, .included⟩, true⟩ => .matchPending
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.valid, .included⟩, false⟩ => .matchPending
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.valid, .finalized⟩, true⟩ => .pdfConfirmed
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.valid, .finalized⟩, false⟩ => .completing
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.invalid, .noInclusion⟩, true⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.invalid, .noInclusion⟩, false⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.invalid, .included⟩, true⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.invalid, .included⟩, false⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.invalid, .finalized⟩, true⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.invalid, .finalized⟩, false⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.pending, .noInclusion⟩, true⟩ => .processing
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.pending, .noInclusion⟩, false⟩ => .processing
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.pending, .included⟩, true⟩ => .matchPending
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.pending, .included⟩, false⟩ => .matchPending
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.pending, .finalized⟩, true⟩ => .completing
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.pending, .finalized⟩, false⟩ => .completing
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.unavailable, .noInclusion⟩, true⟩ => .unavailable
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.unavailable, .noInclusion⟩, false⟩ => .unavailable
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.unavailable, .included⟩, true⟩ => .unavailable
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.unavailable, .included⟩, false⟩ => .unavailable
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.unavailable, .finalized⟩, true⟩ => .unavailable
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.unavailable, .finalized⟩, false⟩ => .unavailable
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.notChecked, .noInclusion⟩, true⟩ => .unavailable
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.notChecked, .noInclusion⟩, false⟩ => .unavailable
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.notChecked, .included⟩, true⟩ => .unavailable
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.notChecked, .included⟩, false⟩ => .unavailable
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.notChecked, .finalized⟩, true⟩ => .unavailable
  | ⟨some ⟨.pdf, true⟩, ⟨true⟩, ⟨.notChecked, .finalized⟩, false⟩ => .unavailable
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.valid, .noInclusion⟩, true⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.valid, .noInclusion⟩, false⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.valid, .included⟩, true⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.valid, .included⟩, false⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.valid, .finalized⟩, true⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.valid, .finalized⟩, false⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.invalid, .noInclusion⟩, true⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.invalid, .noInclusion⟩, false⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.invalid, .included⟩, true⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.invalid, .included⟩, false⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.invalid, .finalized⟩, true⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.invalid, .finalized⟩, false⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.pending, .noInclusion⟩, true⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.pending, .noInclusion⟩, false⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.pending, .included⟩, true⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.pending, .included⟩, false⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.pending, .finalized⟩, true⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.pending, .finalized⟩, false⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.unavailable, .noInclusion⟩, true⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.unavailable, .noInclusion⟩, false⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.unavailable, .included⟩, true⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.unavailable, .included⟩, false⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.unavailable, .finalized⟩, true⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.unavailable, .finalized⟩, false⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.notChecked, .noInclusion⟩, true⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.notChecked, .noInclusion⟩, false⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.notChecked, .included⟩, true⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.notChecked, .included⟩, false⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.notChecked, .finalized⟩, true⟩ => .invalid
  | ⟨some ⟨.pdf, true⟩, ⟨false⟩, ⟨.notChecked, .finalized⟩, false⟩ => .invalid
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.valid, .noInclusion⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.valid, .noInclusion⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.valid, .included⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.valid, .included⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.valid, .finalized⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.valid, .finalized⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.invalid, .noInclusion⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.invalid, .noInclusion⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.invalid, .included⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.invalid, .included⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.invalid, .finalized⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.invalid, .finalized⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.pending, .noInclusion⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.pending, .noInclusion⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.pending, .included⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.pending, .included⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.pending, .finalized⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.pending, .finalized⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.unavailable, .noInclusion⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.unavailable, .noInclusion⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.unavailable, .included⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.unavailable, .included⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.unavailable, .finalized⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.unavailable, .finalized⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.notChecked, .noInclusion⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.notChecked, .noInclusion⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.notChecked, .included⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.notChecked, .included⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.notChecked, .finalized⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨true⟩, ⟨.notChecked, .finalized⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.valid, .noInclusion⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.valid, .noInclusion⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.valid, .included⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.valid, .included⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.valid, .finalized⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.valid, .finalized⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.invalid, .noInclusion⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.invalid, .noInclusion⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.invalid, .included⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.invalid, .included⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.invalid, .finalized⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.invalid, .finalized⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.pending, .noInclusion⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.pending, .noInclusion⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.pending, .included⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.pending, .included⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.pending, .finalized⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.pending, .finalized⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.unavailable, .noInclusion⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.unavailable, .noInclusion⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.unavailable, .included⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.unavailable, .included⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.unavailable, .finalized⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.unavailable, .finalized⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.notChecked, .noInclusion⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.notChecked, .noInclusion⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.notChecked, .included⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.notChecked, .included⟩, false⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.notChecked, .finalized⟩, true⟩ => .mismatch
  | ⟨some ⟨.pdf, false⟩, ⟨false⟩, ⟨.notChecked, .finalized⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.valid, .noInclusion⟩, true⟩ => .processing
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.valid, .noInclusion⟩, false⟩ => .processing
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.valid, .included⟩, true⟩ => .matchPending
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.valid, .included⟩, false⟩ => .matchPending
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.valid, .finalized⟩, true⟩ => .digestConfirmed
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.valid, .finalized⟩, false⟩ => .completing
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.invalid, .noInclusion⟩, true⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.invalid, .noInclusion⟩, false⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.invalid, .included⟩, true⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.invalid, .included⟩, false⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.invalid, .finalized⟩, true⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.invalid, .finalized⟩, false⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.pending, .noInclusion⟩, true⟩ => .processing
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.pending, .noInclusion⟩, false⟩ => .processing
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.pending, .included⟩, true⟩ => .matchPending
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.pending, .included⟩, false⟩ => .matchPending
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.pending, .finalized⟩, true⟩ => .completing
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.pending, .finalized⟩, false⟩ => .completing
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.unavailable, .noInclusion⟩, true⟩ => .unavailable
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.unavailable, .noInclusion⟩, false⟩ => .unavailable
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.unavailable, .included⟩, true⟩ => .unavailable
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.unavailable, .included⟩, false⟩ => .unavailable
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.unavailable, .finalized⟩, true⟩ => .unavailable
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.unavailable, .finalized⟩, false⟩ => .unavailable
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.notChecked, .noInclusion⟩, true⟩ => .unavailable
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.notChecked, .noInclusion⟩, false⟩ => .unavailable
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.notChecked, .included⟩, true⟩ => .unavailable
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.notChecked, .included⟩, false⟩ => .unavailable
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.notChecked, .finalized⟩, true⟩ => .unavailable
  | ⟨some ⟨.digest, true⟩, ⟨true⟩, ⟨.notChecked, .finalized⟩, false⟩ => .unavailable
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.valid, .noInclusion⟩, true⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.valid, .noInclusion⟩, false⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.valid, .included⟩, true⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.valid, .included⟩, false⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.valid, .finalized⟩, true⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.valid, .finalized⟩, false⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.invalid, .noInclusion⟩, true⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.invalid, .noInclusion⟩, false⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.invalid, .included⟩, true⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.invalid, .included⟩, false⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.invalid, .finalized⟩, true⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.invalid, .finalized⟩, false⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.pending, .noInclusion⟩, true⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.pending, .noInclusion⟩, false⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.pending, .included⟩, true⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.pending, .included⟩, false⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.pending, .finalized⟩, true⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.pending, .finalized⟩, false⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.unavailable, .noInclusion⟩, true⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.unavailable, .noInclusion⟩, false⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.unavailable, .included⟩, true⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.unavailable, .included⟩, false⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.unavailable, .finalized⟩, true⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.unavailable, .finalized⟩, false⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.notChecked, .noInclusion⟩, true⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.notChecked, .noInclusion⟩, false⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.notChecked, .included⟩, true⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.notChecked, .included⟩, false⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.notChecked, .finalized⟩, true⟩ => .invalid
  | ⟨some ⟨.digest, true⟩, ⟨false⟩, ⟨.notChecked, .finalized⟩, false⟩ => .invalid
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.valid, .noInclusion⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.valid, .noInclusion⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.valid, .included⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.valid, .included⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.valid, .finalized⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.valid, .finalized⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.invalid, .noInclusion⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.invalid, .noInclusion⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.invalid, .included⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.invalid, .included⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.invalid, .finalized⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.invalid, .finalized⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.pending, .noInclusion⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.pending, .noInclusion⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.pending, .included⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.pending, .included⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.pending, .finalized⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.pending, .finalized⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.unavailable, .noInclusion⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.unavailable, .noInclusion⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.unavailable, .included⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.unavailable, .included⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.unavailable, .finalized⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.unavailable, .finalized⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.notChecked, .noInclusion⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.notChecked, .noInclusion⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.notChecked, .included⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.notChecked, .included⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.notChecked, .finalized⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨true⟩, ⟨.notChecked, .finalized⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.valid, .noInclusion⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.valid, .noInclusion⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.valid, .included⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.valid, .included⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.valid, .finalized⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.valid, .finalized⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.invalid, .noInclusion⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.invalid, .noInclusion⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.invalid, .included⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.invalid, .included⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.invalid, .finalized⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.invalid, .finalized⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.pending, .noInclusion⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.pending, .noInclusion⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.pending, .included⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.pending, .included⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.pending, .finalized⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.pending, .finalized⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.unavailable, .noInclusion⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.unavailable, .noInclusion⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.unavailable, .included⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.unavailable, .included⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.unavailable, .finalized⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.unavailable, .finalized⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.notChecked, .noInclusion⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.notChecked, .noInclusion⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.notChecked, .included⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.notChecked, .included⟩, false⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.notChecked, .finalized⟩, true⟩ => .mismatch
  | ⟨some ⟨.digest, false⟩, ⟨false⟩, ⟨.notChecked, .finalized⟩, false⟩ => .mismatch

/-- For every result, `outcome` agrees with the recorded table. -/
theorem outcome_eq_pythonOutcome (r : VerificationResult) : outcome r = pythonOutcome r := by
  obtain ⟨document, ⟨matched⟩, ⟨status, finality⟩, ready⟩ := r
  rcases document with _ | ⟨kind, digestMatches⟩ <;> cases matched <;> cases status <;> cases finality <;>
    cases ready <;> (try cases kind) <;> (try cases digestMatches) <;> rfl

def pythonAccepts : PackageKind → Bool → Bool → Bool → Bool
  | .evidence, true, true, true => true
  | .evidence, true, true, false => false
  | .evidence, true, false, true => false
  | .evidence, true, false, false => false
  | .evidence, false, true, true => false
  | .evidence, false, true, false => false
  | .evidence, false, false, true => false
  | .evidence, false, false, false => false
  | .evidenceBeforeFinality, true, true, true => false
  | .evidenceBeforeFinality, true, true, false => true
  | .evidenceBeforeFinality, true, false, true => false
  | .evidenceBeforeFinality, true, false, false => false
  | .evidenceBeforeFinality, false, true, true => false
  | .evidenceBeforeFinality, false, true, false => false
  | .evidenceBeforeFinality, false, false, true => false
  | .evidenceBeforeFinality, false, false, false => false
  | .pendingRecordBackup, true, true, true => false
  | .pendingRecordBackup, true, true, false => true
  | .pendingRecordBackup, true, false, true => true
  | .pendingRecordBackup, true, false, false => true
  | .pendingRecordBackup, false, true, true => true
  | .pendingRecordBackup, false, true, false => true
  | .pendingRecordBackup, false, false, true => true
  | .pendingRecordBackup, false, false, false => true

/-- For every kind and choice of parts, `kindMatchesContent` agrees with the recorded table. -/
theorem kindMatchesContent_eq_pythonAccepts (k : PackageKind) (t i f : Bool) :
    kindMatchesContent k t i f = pythonAccepts k t i f := by
  cases k <;> cases t <;> cases i <;> cases f <;> rfl

end Checker.OutcomeExamples
