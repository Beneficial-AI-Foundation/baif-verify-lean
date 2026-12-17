module

prelude
public import CODE.Checker.Types

@[expose] public section

namespace Checker

/-! ## The receipt's shape rule -/

/-- `Receipt._kind_matches_content`: `true` exactly when the Python validator does not raise.
`hasTransaction`, `hasInclusion` and `hasFinality` say whether the receipt's `transaction`,
`inclusion` and `finality` are there (in Python: not `None`). -/
def kindMatchesContent (kind : PackageKind) (hasTransaction hasInclusion hasFinality : Bool) : Bool :=
  -- complete = None not in (self.transaction, self.inclusion, self.finality)
  let complete := hasTransaction && hasInclusion && hasFinality
  -- if (self.package_kind == "evidence") != complete: raise ValueError(...)
  if (kind matches .evidence) != complete then false
  -- if self.package_kind == "evidence_before_finality" and None in (self.transaction, self.inclusion): raise ValueError(...)
  else if (kind matches .evidenceBeforeFinality) && (!hasTransaction || !hasInclusion) then false
  -- return self
  else true

/-! ## outcome -/

/-- Python's `result.document and not result.document.digest_matches`: a document was checked,
and it differs from the recorded one. -/
def documentDiffers : Option DocumentResult → Bool
  | some d => !d.digestMatches
  | none => false

/-- `outcome`: the single outcome to present. -/
def outcome (r : VerificationResult) : Outcome :=
  -- if result.document and not result.document.digest_matches: return Outcome.MISMATCH
  if documentDiffers r.document then .mismatch
  -- if not result.commitment.matches or result.chain.status == ChainStatus.INVALID: return Outcome.INVALID
  else if !r.commitment.matched || (r.chain.status matches .invalid) then .invalid
  -- if result.chain.status in (ChainStatus.UNAVAILABLE, ChainStatus.NOT_CHECKED): return Outcome.UNAVAILABLE
  else if r.chain.status matches .unavailable | .notChecked then .unavailable
  -- if result.chain.finality == Finality.FINALIZED:
  else if r.chain.finality matches .finalized then
    -- if not (result.chain.status == ChainStatus.VALID and result.evidence_ready): return Outcome.COMPLETING
    if !((r.chain.status matches .valid) && r.evidenceReady) then .completing
    else
      match r.document with
      -- if result.document is None: return Outcome.CONFIRMED_NO_FILE
      | none => .confirmedNoFile
      -- return Outcome.PDF_CONFIRMED if result.document.input_kind == InputKind.PDF else Outcome.DIGEST_CONFIRMED
      | some d => if d.inputKind matches .pdf then .pdfConfirmed else .digestConfirmed
  -- if result.chain.finality == Finality.INCLUDED:
  else if r.chain.finality matches .included then
    -- return Outcome.MATCH_PENDING if result.document else Outcome.PENDING
    match r.document with
    | some _ => .matchPending
    | none => .pending
  -- return Outcome.PROCESSING
  else .processing

end Checker
