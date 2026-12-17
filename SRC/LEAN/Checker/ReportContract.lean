/-
The document option errors and the sentences on stderr for a result. The tables are literal ASCII transcriptions
of independent.py:38-65, with the two substitutions of lines 182-193 as parameters.
Used by X31_stderr and the command line requirements.
-/
module

public import Checker.Report

@[expose] public section

namespace Checker.ReportContract

def ascii (s : String) : List UInt8 := s.toList.map (fun c => c.toNat.toUInt8)

/-- argparse names the option with the empty value. -/
def emptyDocument (pdf : Bool) : List UInt8 :=
  if pdf then ascii "argument --pdf: value must not be empty"
  else ascii "argument --sha256: value must not be empty"

/-- SAYS. -/
def normal (date why : List UInt8) : Outcome → List UInt8
  | .pdfConfirmed => ascii "This PDF matches the version recorded on " ++ date ++ ascii "."
  | .digestConfirmed => ascii "This fingerprint matches the version recorded on " ++ date ++
      ascii ". No PDF was examined."
  | .confirmedNoFile => ascii "The evidence is valid and final: recorded on " ++ date ++
      ascii ". Give a PDF (--pdf) to check it against."
  | .matchPending => ascii "The document matches, but the timestamp is not final yet."
  | .pending => ascii "The timestamp is not final yet; this is a record backup, not completed evidence."
  | .processing => ascii "There is no blockchain inclusion yet; this is a record backup."
  | .completing => ascii "The transaction is final now, but this file is a record backup: download fresh evidence."
  | .mismatch => ascii "This document differs from the recorded version."
  | .invalid => ascii "The evidence does not hold: " ++ why ++ ascii "."
  | .unavailable => ascii "The check could not be completed: " ++ why ++
      ascii ". Nothing is wrong with the evidence on that account."

/-- EARLY takes precedence over SAYS on just three outcomes. -/
def ordinary (early : Bool) (date why : List UInt8) (o : Outcome) : List UInt8 :=
  match early, o with
  | true, .pending => ascii "Recorded on Ethereum on " ++ date ++
      ascii " (provisional), not final yet. Check again in about 20 minutes: this same file then verifies."
  | true, .matchPending => ascii "The document matches. It was recorded on Ethereum on " ++ date ++
      ascii " (provisional), not final yet. Check again in about 20 minutes: this same file then verifies."
  | true, .processing =>
      ascii "Ethereum shows this record's transaction in no final block yet: it may have moved or been replaced. Check again later: this same file then verifies."
  | _, _ => normal date why o

/-- FAILED_NOT_FINAL first, then the REASONS entries, then the ordinary sentence. -/
def sentence (reason : Option ChainReason) (early : Bool) (date why : List UInt8) (o : Outcome) : List UInt8 :=
  match reason with
  | some .execution =>
    if o = .pending ∨ o = .matchPending then
      ascii "Its transaction failed on Ethereum (not final yet), so this file will not verify. The record's page shows what happens next."
    else ascii "The evidence does not hold: its transaction failed on Ethereum. The record's page shows what happens next."
  | some .blockTime =>
    ascii "The evidence does not hold: it states another date than its block's on Ethereum (block_time)."
  | some .notLocated =>
    ascii "It could not be checked: its transaction was not found in the blocks searched after the one it names. Try a larger --search-ahead, or another provider."
  | some .usedBeforeWindow =>
    ascii "It could not be checked: its nonce was used before the blocks searched. Try a larger --search-back, or another provider."
  | some .nonceUsedByUnreadableTransaction =>
    ascii "It could not be checked: the provider lists a transaction of a type this checker does not read at its nonce. If so, this file's transaction can never be final. Try another provider. The record's page shows what happens next."
  | some .nonceUsedByOtherTransaction =>
    ascii "The evidence does not hold: another transaction took its nonce on Ethereum, so its transaction can never be final. The record's page shows what happens next."
  | _ => ordinary early date why o

private theorem rc_normal (o : Outcome) (r : Report) :
    Render.saysText o r = normal (Render.dateText r) (Render.reasonText r) o := by
  cases o <;> rfl

private theorem rc_ordinary (early : Bool) (o : Outcome) (r : Report) :
    Render.earlyOrSays early o r =
      ordinary early (Render.dateText r) (Render.reasonText r) o := by
  cases early <;> cases o <;>
    simp only [Render.earlyOrSays, ordinary, rc_normal, Bool.false_eq_true, ↓reduceIte]
  all_goals first | decide +kernel | (congr 2 <;> decide +kernel)

theorem sentence_eq (e : Evidence) (o : Outcome) (r : Report) :
    Render.sentence e o r =
      sentence r.chain.reason e.rawEarly (Render.dateText r) (Render.reasonText r) o := by
  unfold Render.sentence
  cases r.chain.reason with
  | none => exact rc_ordinary _ _ _
  | some why =>
    cases why <;> simp only [Render.reasonSentence, sentence, rc_ordinary]
    all_goals first | decide +kernel | (cases o <;> decide +kernel)

end Checker.ReportContract
