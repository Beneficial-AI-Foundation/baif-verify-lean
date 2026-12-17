module

prelude
public import Init.Data.List.Basic
public import Init.Data.UInt.Basic
public import Checker.Types
public import Checker.Outcome
public import Checker.Protocol
public import Checker.Api
public import Checker.Time

@[expose] public section

namespace Checker

/-- What a run shows: the exit code, and the bytes written to stdout and stderr. -/
structure Rendered where
  exit : Nat
  stdout : List UInt8
  stderr : List UInt8

/-- The exit code of an outcome (independent.py:194): 0 for the three confirmed outcomes, 1 for
`mismatch` and `invalid`, 2 for the others. -/
def exitOf : Outcome → Nat
  | .pdfConfirmed => 0
  | .digestConfirmed => 0
  | .confirmedNoFile => 0
  | .mismatch => 1
  | .invalid => 1
  | .matchPending => 2
  | .pending => 2
  | .processing => 2
  | .completing => 2
  | .unavailable => 2

namespace Render

/-- `SAYS["pdf_confirmed"]` (independent.py:38-47) before `{date}`. -/
def saysPdfConfirmedA : List UInt8 :=
  [84, 104, 105, 115, 32, 80, 68, 70, 32, 109, 97, 116, 99, 104, 101, 115, 32, 116, 104, 101, 32, 118,
   101, 114, 115, 105, 111, 110, 32, 114, 101, 99, 111, 114, 100, 101, 100, 32, 111, 110, 32]  -- "This PDF matches the version recorded on "

/-- `SAYS["pdf_confirmed"]` after `{date}`. -/
def saysPdfConfirmedB : List UInt8 :=
  [46]  -- "."

/-- `SAYS["digest_confirmed"]` (independent.py:38-47) before `{date}`. -/
def saysDigestConfirmedA : List UInt8 :=
  [84, 104, 105, 115, 32, 102, 105, 110, 103, 101, 114, 112, 114, 105, 110, 116, 32, 109, 97, 116, 99,
   104, 101, 115, 32, 116, 104, 101, 32, 118, 101, 114, 115, 105, 111, 110, 32, 114, 101, 99, 111, 114,
   100, 101, 100, 32, 111, 110, 32]  -- "This fingerprint matches the version recorded on "

/-- `SAYS["digest_confirmed"]` after `{date}`. -/
def saysDigestConfirmedB : List UInt8 :=
  [46, 32, 78, 111, 32, 80, 68, 70, 32, 119, 97, 115, 32, 101, 120, 97, 109, 105, 110, 101, 100, 46]  -- ". No PDF was examined."

/-- `SAYS["confirmed_no_file"]` (independent.py:38-47) before `{date}`. -/
def saysConfirmedNoFileA : List UInt8 :=
  [84, 104, 101, 32, 101, 118, 105, 100, 101, 110, 99, 101, 32, 105, 115, 32, 118, 97, 108, 105, 100,
   32, 97, 110, 100, 32, 102, 105, 110, 97, 108, 58, 32, 114, 101, 99, 111, 114, 100, 101, 100, 32,
   111, 110, 32]  -- "The evidence is valid and final: recorded on "

/-- `SAYS["confirmed_no_file"]` after `{date}`. -/
def saysConfirmedNoFileB : List UInt8 :=
  [46, 32, 71, 105, 118, 101, 32, 97, 32, 80, 68, 70, 32, 40, 45, 45, 112, 100, 102, 41, 32, 116, 111,
   32, 99, 104, 101, 99, 107, 32, 105, 116, 32, 97, 103, 97, 105, 110, 115, 116, 46]  -- ". Give a PDF (--pdf) to check it against."

/-- `SAYS["match_pending"]` (independent.py:38-47). -/
def saysMatchPending : List UInt8 :=
  [84, 104, 101, 32, 100, 111, 99, 117, 109, 101, 110, 116, 32, 109, 97, 116, 99, 104, 101, 115, 44,
   32, 98, 117, 116, 32, 116, 104, 101, 32, 116, 105, 109, 101, 115, 116, 97, 109, 112, 32, 105, 115,
   32, 110, 111, 116, 32, 102, 105, 110, 97, 108, 32, 121, 101, 116, 46]  -- "The document matches, but the timestamp is not final yet."

/-- `SAYS["pending"]` (independent.py:38-47). -/
def saysPending : List UInt8 :=
  [84, 104, 101, 32, 116, 105, 109, 101, 115, 116, 97, 109, 112, 32, 105, 115, 32, 110, 111, 116, 32,
   102, 105, 110, 97, 108, 32, 121, 101, 116, 59, 32, 116, 104, 105, 115, 32, 105, 115, 32, 97, 32,
   114, 101, 99, 111, 114, 100, 32, 98, 97, 99, 107, 117, 112, 44, 32, 110, 111, 116, 32, 99, 111, 109,
   112, 108, 101, 116, 101, 100, 32, 101, 118, 105, 100, 101, 110, 99, 101, 46]

/-- `SAYS["processing"]` (independent.py:38-47). -/
def saysProcessing : List UInt8 :=
  [84, 104, 101, 114, 101, 32, 105, 115, 32, 110, 111, 32, 98, 108, 111, 99, 107, 99, 104, 97, 105,
   110, 32, 105, 110, 99, 108, 117, 115, 105, 111, 110, 32, 121, 101, 116, 59, 32, 116, 104, 105, 115,
   32, 105, 115, 32, 97, 32, 114, 101, 99, 111, 114, 100, 32, 98, 97, 99, 107, 117, 112, 46]

/-- `SAYS["completing"]` (independent.py:38-47). -/
def saysCompleting : List UInt8 :=
  [84, 104, 101, 32, 116, 114, 97, 110, 115, 97, 99, 116, 105, 111, 110, 32, 105, 115, 32, 102, 105,
   110, 97, 108, 32, 110, 111, 119, 44, 32, 98, 117, 116, 32, 116, 104, 105, 115, 32, 102, 105, 108,
   101, 32, 105, 115, 32, 97, 32, 114, 101, 99, 111, 114, 100, 32, 98, 97, 99, 107, 117, 112, 58, 32,
   100, 111, 119, 110, 108, 111, 97, 100, 32, 102, 114, 101, 115, 104, 32, 101, 118, 105, 100, 101,
   110, 99, 101, 46]

/-- `SAYS["mismatch"]` (independent.py:38-47). -/
def saysMismatch : List UInt8 :=
  [84, 104, 105, 115, 32, 100, 111, 99, 117, 109, 101, 110, 116, 32, 100, 105, 102, 102, 101, 114, 115,
   32, 102, 114, 111, 109, 32, 116, 104, 101, 32, 114, 101, 99, 111, 114, 100, 101, 100, 32, 118, 101,
   114, 115, 105, 111, 110, 46]  -- "This document differs from the recorded version."

/-- `SAYS["invalid"]` (independent.py:38-47) before `{reason}`. -/
def saysInvalidA : List UInt8 :=
  [84, 104, 101, 32, 101, 118, 105, 100, 101, 110, 99, 101, 32, 100, 111, 101, 115, 32, 110, 111, 116,
   32, 104, 111, 108, 100, 58, 32]  -- "The evidence does not hold: "

/-- `SAYS["invalid"]` after `{reason}`. -/
def saysInvalidB : List UInt8 :=
  [46]  -- "."

/-- `SAYS["unavailable"]` (independent.py:38-47) before `{reason}`. -/
def saysUnavailableA : List UInt8 :=
  [84, 104, 101, 32, 99, 104, 101, 99, 107, 32, 99, 111, 117, 108, 100, 32, 110, 111, 116, 32, 98, 101,
   32, 99, 111, 109, 112, 108, 101, 116, 101, 100, 58, 32]  -- "The check could not be completed: "

/-- `SAYS["unavailable"]` after `{reason}`. -/
def saysUnavailableB : List UInt8 :=
  [46, 32, 78, 111, 116, 104, 105, 110, 103, 32, 105, 115, 32, 119, 114, 111, 110, 103, 32, 119, 105,
   116, 104, 32, 116, 104, 101, 32, 101, 118, 105, 100, 101, 110, 99, 101, 32, 111, 110, 32, 116, 104,
   97, 116, 32, 97, 99, 99, 111, 117, 110, 116, 46]  -- ". Nothing is wrong with the evidence on that account."

/-- `EARLY["pending"]` (independent.py:48-52) before `{date}`. -/
def earlyPendingA : List UInt8 :=
  [82, 101, 99, 111, 114, 100, 101, 100, 32, 111, 110, 32, 69, 116, 104, 101, 114, 101, 117, 109, 32,
   111, 110, 32]  -- "Recorded on Ethereum on "

/-- `EARLY["pending"]` after `{date}`. -/
def earlyPendingB : List UInt8 :=
  [32, 40, 112, 114, 111, 118, 105, 115, 105, 111, 110, 97, 108, 41, 44, 32, 110, 111, 116, 32, 102,
   105, 110, 97, 108, 32, 121, 101, 116, 46, 32, 67, 104, 101, 99, 107, 32, 97, 103, 97, 105, 110, 32,
   105, 110, 32, 97, 98, 111, 117, 116, 32, 50, 48, 32, 109, 105, 110, 117, 116, 101, 115, 58, 32, 116,
   104, 105, 115, 32, 115, 97, 109, 101, 32, 102, 105, 108, 101, 32, 116, 104, 101, 110, 32, 118, 101,
   114, 105, 102, 105, 101, 115, 46]

/-- `EARLY["match_pending"]` (independent.py:48-52) before `{date}`. -/
def earlyMatchPendingA : List UInt8 :=
  [84, 104, 101, 32, 100, 111, 99, 117, 109, 101, 110, 116, 32, 109, 97, 116, 99, 104, 101, 115, 46,
   32, 73, 116, 32, 119, 97, 115, 32, 114, 101, 99, 111, 114, 100, 101, 100, 32, 111, 110, 32, 69, 116,
   104, 101, 114, 101, 117, 109, 32, 111, 110, 32]  -- "The document matches. It was recorded on Ethereum on "

/-- `EARLY["match_pending"]` after `{date}`. -/
def earlyMatchPendingB : List UInt8 :=
  [32, 40, 112, 114, 111, 118, 105, 115, 105, 111, 110, 97, 108, 41, 44, 32, 110, 111, 116, 32, 102,
   105, 110, 97, 108, 32, 121, 101, 116, 46, 32, 67, 104, 101, 99, 107, 32, 97, 103, 97, 105, 110, 32,
   105, 110, 32, 97, 98, 111, 117, 116, 32, 50, 48, 32, 109, 105, 110, 117, 116, 101, 115, 58, 32, 116,
   104, 105, 115, 32, 115, 97, 109, 101, 32, 102, 105, 108, 101, 32, 116, 104, 101, 110, 32, 118, 101,
   114, 105, 102, 105, 101, 115, 46]

/-- `EARLY["processing"]` (independent.py:48-52). -/
def earlyProcessing : List UInt8 :=
  [69, 116, 104, 101, 114, 101, 117, 109, 32, 115, 104, 111, 119, 115, 32, 116, 104, 105, 115, 32, 114,
   101, 99, 111, 114, 100, 39, 115, 32, 116, 114, 97, 110, 115, 97, 99, 116, 105, 111, 110, 32, 105,
   110, 32, 110, 111, 32, 102, 105, 110, 97, 108, 32, 98, 108, 111, 99, 107, 32, 121, 101, 116, 58, 32,
   105, 116, 32, 109, 97, 121, 32, 104, 97, 118, 101, 32, 109, 111, 118, 101, 100, 32, 111, 114, 32,
   98, 101, 101, 110, 32, 114, 101, 112, 108, 97, 99, 101, 100, 46, 32, 67, 104, 101, 99, 107, 32, 97,
   103, 97, 105, 110, 32, 108, 97, 116, 101, 114, 58, 32, 116, 104, 105, 115, 32, 115, 97, 109, 101,
   32, 102, 105, 108, 101, 32, 116, 104, 101, 110, 32, 118, 101, 114, 105, 102, 105, 101, 115, 46]

/-- `REASONS["block_time"]` (independent.py:54-64). -/
def reasonsBlockTime : List UInt8 :=
  [84, 104, 101, 32, 101, 118, 105, 100, 101, 110, 99, 101, 32, 100, 111, 101, 115, 32, 110, 111, 116,
   32, 104, 111, 108, 100, 58, 32, 105, 116, 32, 115, 116, 97, 116, 101, 115, 32, 97, 110, 111, 116,
   104, 101, 114, 32, 100, 97, 116, 101, 32, 116, 104, 97, 110, 32, 105, 116, 115, 32, 98, 108, 111,
   99, 107, 39, 115, 32, 111, 110, 32, 69, 116, 104, 101, 114, 101, 117, 109, 32, 40, 98, 108, 111, 99,
   107, 95, 116, 105, 109, 101, 41, 46]

/-- `REASONS["not_located"]` (independent.py:54-64). -/
def reasonsNotLocated : List UInt8 :=
  [73, 116, 32, 99, 111, 117, 108, 100, 32, 110, 111, 116, 32, 98, 101, 32, 99, 104, 101, 99, 107, 101,
   100, 58, 32, 105, 116, 115, 32, 116, 114, 97, 110, 115, 97, 99, 116, 105, 111, 110, 32, 119, 97,
   115, 32, 110, 111, 116, 32, 102, 111, 117, 110, 100, 32, 105, 110, 32, 116, 104, 101, 32, 98, 108,
   111, 99, 107, 115, 32, 115, 101, 97, 114, 99, 104, 101, 100, 32, 97, 102, 116, 101, 114, 32, 116,
   104, 101, 32, 111, 110, 101, 32, 105, 116, 32, 110, 97, 109, 101, 115, 46, 32, 84, 114, 121, 32, 97,
   32, 108, 97, 114, 103, 101, 114, 32, 45, 45, 115, 101, 97, 114, 99, 104, 45, 97, 104, 101, 97, 100,
   44, 32, 111, 114, 32, 97, 110, 111, 116, 104, 101, 114, 32, 112, 114, 111, 118, 105, 100, 101, 114,
   46]

/-- `REASONS["used_before_window"]` (independent.py:54-64). -/
def reasonsUsedBeforeWindow : List UInt8 :=
  [73, 116, 32, 99, 111, 117, 108, 100, 32, 110, 111, 116, 32, 98, 101, 32, 99, 104, 101, 99, 107, 101,
   100, 58, 32, 105, 116, 115, 32, 110, 111, 110, 99, 101, 32, 119, 97, 115, 32, 117, 115, 101, 100,
   32, 98, 101, 102, 111, 114, 101, 32, 116, 104, 101, 32, 98, 108, 111, 99, 107, 115, 32, 115, 101,
   97, 114, 99, 104, 101, 100, 46, 32, 84, 114, 121, 32, 97, 32, 108, 97, 114, 103, 101, 114, 32, 45,
   45, 115, 101, 97, 114, 99, 104, 45, 98, 97, 99, 107, 44, 32, 111, 114, 32, 97, 110, 111, 116, 104,
   101, 114, 32, 112, 114, 111, 118, 105, 100, 101, 114, 46]

/-- `REASONS["nonce_used_by_unreadable_transaction"]` (independent.py:54-64). -/
def reasonsNonceUsedByUnreadableTransaction : List UInt8 :=
  [73, 116, 32, 99, 111, 117, 108, 100, 32, 110, 111, 116, 32, 98, 101, 32, 99, 104, 101, 99, 107, 101,
   100, 58, 32, 116, 104, 101, 32, 112, 114, 111, 118, 105, 100, 101, 114, 32, 108, 105, 115, 116, 115,
   32, 97, 32, 116, 114, 97, 110, 115, 97, 99, 116, 105, 111, 110, 32, 111, 102, 32, 97, 32, 116, 121,
   112, 101, 32, 116, 104, 105, 115, 32, 99, 104, 101, 99, 107, 101, 114, 32, 100, 111, 101, 115, 32,
   110, 111, 116, 32, 114, 101, 97, 100, 32, 97, 116, 32, 105, 116, 115, 32, 110, 111, 110, 99, 101,
   46, 32, 73, 102, 32, 115, 111, 44, 32, 116, 104, 105, 115, 32, 102, 105, 108, 101, 39, 115, 32, 116,
   114, 97, 110, 115, 97, 99, 116, 105, 111, 110, 32, 99, 97, 110, 32, 110, 101, 118, 101, 114, 32, 98,
   101, 32, 102, 105, 110, 97, 108, 46, 32, 84, 114, 121, 32, 97, 110, 111, 116, 104, 101, 114, 32,
   112, 114, 111, 118, 105, 100, 101, 114, 46, 32, 84, 104, 101, 32, 114, 101, 99, 111, 114, 100, 39,
   115, 32, 112, 97, 103, 101, 32, 115, 104, 111, 119, 115, 32, 119, 104, 97, 116, 32, 104, 97, 112,
   112, 101, 110, 115, 32, 110, 101, 120, 116, 46]

/-- `REASONS["nonce_used_by_other_transaction"]` (independent.py:54-64). -/
def reasonsNonceUsedByOtherTransaction : List UInt8 :=
  [84, 104, 101, 32, 101, 118, 105, 100, 101, 110, 99, 101, 32, 100, 111, 101, 115, 32, 110, 111, 116,
   32, 104, 111, 108, 100, 58, 32, 97, 110, 111, 116, 104, 101, 114, 32, 116, 114, 97, 110, 115, 97,
   99, 116, 105, 111, 110, 32, 116, 111, 111, 107, 32, 105, 116, 115, 32, 110, 111, 110, 99, 101, 32,
   111, 110, 32, 69, 116, 104, 101, 114, 101, 117, 109, 44, 32, 115, 111, 32, 105, 116, 115, 32, 116,
   114, 97, 110, 115, 97, 99, 116, 105, 111, 110, 32, 99, 97, 110, 32, 110, 101, 118, 101, 114, 32, 98,
   101, 32, 102, 105, 110, 97, 108, 46, 32, 84, 104, 101, 32, 114, 101, 99, 111, 114, 100, 39, 115, 32,
   112, 97, 103, 101, 32, 115, 104, 111, 119, 115, 32, 119, 104, 97, 116, 32, 104, 97, 112, 112, 101,
   110, 115, 32, 110, 101, 120, 116, 46]

/-- `REASONS["execution"]` (independent.py:54-64). -/
def reasonsExecution : List UInt8 :=
  [84, 104, 101, 32, 101, 118, 105, 100, 101, 110, 99, 101, 32, 100, 111, 101, 115, 32, 110, 111, 116,
   32, 104, 111, 108, 100, 58, 32, 105, 116, 115, 32, 116, 114, 97, 110, 115, 97, 99, 116, 105, 111,
   110, 32, 102, 97, 105, 108, 101, 100, 32, 111, 110, 32, 69, 116, 104, 101, 114, 101, 117, 109, 46,
   32, 84, 104, 101, 32, 114, 101, 99, 111, 114, 100, 39, 115, 32, 112, 97, 103, 101, 32, 115, 104,
   111, 119, 115, 32, 119, 104, 97, 116, 32, 104, 97, 112, 112, 101, 110, 115, 32, 110, 101, 120, 116,
   46]

/-- `FAILED_NOT_FINAL` (independent.py:65). -/
def failedNotFinal : List UInt8 :=
  [73, 116, 115, 32, 116, 114, 97, 110, 115, 97, 99, 116, 105, 111, 110, 32, 102, 97, 105, 108, 101,
   100, 32, 111, 110, 32, 69, 116, 104, 101, 114, 101, 117, 109, 32, 40, 110, 111, 116, 32, 102, 105,
   110, 97, 108, 32, 121, 101, 116, 41, 44, 32, 115, 111, 32, 116, 104, 105, 115, 32, 102, 105, 108,
   101, 32, 119, 105, 108, 108, 32, 110, 111, 116, 32, 118, 101, 114, 105, 102, 121, 46, 32, 84, 104,
   101, 32, 114, 101, 99, 111, 114, 100, 39, 115, 32, 112, 97, 103, 101, 32, 115, 104, 111, 119, 115,
   32, 119, 104, 97, 116, 32, 104, 97, 112, 112, 101, 110, 115, 32, 110, 101, 120, 116, 46]

/-- The date when the result has no time (independent.py:183). -/
def unknownTime : List UInt8 :=
  [97, 110, 32, 117, 110, 107, 110, 111, 119, 110, 32, 116, 105, 109, 101]  -- "an unknown time"

/-- The reason word when the result has no reason and the commitment differs (independent.py:192). -/
def wordCommitment : List UInt8 :=
  [99, 111, 109, 109, 105, 116, 109, 101, 110, 116]  -- "commitment"

/-- The reason word otherwise (independent.py:192); never reached: verify gives a reason or a differing commitment whenever the sentence reads it. -/
def wordEvidence : List UInt8 :=
  [101, 118, 105, 100, 101, 110, 99, 101]  -- "evidence"

/-- The usage lines that argparse writes before an error, at `COLUMNS=80` (DIS-25: the Lean's text does not follow `COLUMNS`). -/
def usageText : List UInt8 :=
  [117, 115, 97, 103, 101, 58, 32, 98, 97, 105, 102, 45, 118, 101, 114, 105, 102, 121, 32, 91, 45, 104,
   93, 32, 45, 45, 114, 112, 99, 32, 82, 80, 67, 32, 91, 45, 45, 112, 100, 102, 32, 80, 68, 70, 32,
   124, 32, 45, 45, 115, 104, 97, 50, 53, 54, 32, 83, 72, 65, 50, 53, 54, 93, 10, 32, 32, 32, 32, 32,
   32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 91, 45, 45, 115, 105, 103, 110, 101, 114,
   115, 32, 83, 73, 71, 78, 69, 82, 83, 93, 32, 91, 45, 45, 115, 101, 97, 114, 99, 104, 45, 98, 97, 99,
   107, 32, 78, 93, 32, 91, 45, 45, 115, 101, 97, 114, 99, 104, 45, 97, 104, 101, 97, 100, 32, 78, 93,
   10, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 101, 118, 105, 100,
   101, 110, 99, 101, 10]

/-- What argparse writes after the usage lines, before the message (`%(prog)s: error: `). -/
def errorPrefix : List UInt8 :=
  [98, 97, 105, 102, 45, 118, 101, 114, 105, 102, 121, 58, 32, 101, 114, 114, 111, 114, 58, 32]  -- "baif-verify: error: "

/-- The help that `-h` and `--help` write on stdout, at `COLUMNS=80` (DIS-25). -/
def helpText : List UInt8 :=
  [117, 115, 97, 103, 101, 58, 32, 98, 97, 105, 102, 45, 118, 101, 114, 105, 102, 121, 32, 91, 45, 104,
   93, 32, 45, 45, 114, 112, 99, 32, 82, 80, 67, 32, 91, 45, 45, 112, 100, 102, 32, 80, 68, 70, 32,
   124, 32, 45, 45, 115, 104, 97, 50, 53, 54, 32, 83, 72, 65, 50, 53, 54, 93, 10, 32, 32, 32, 32, 32,
   32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 91, 45, 45, 115, 105, 103, 110, 101, 114,
   115, 32, 83, 73, 71, 78, 69, 82, 83, 93, 32, 91, 45, 45, 115, 101, 97, 114, 99, 104, 45, 98, 97, 99,
   107, 32, 78, 93, 32, 91, 45, 45, 115, 101, 97, 114, 99, 104, 45, 97, 104, 101, 97, 100, 32, 78, 93,
   10, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 101, 118, 105, 100,
   101, 110, 99, 101, 10, 10, 98, 97, 105, 102, 45, 118, 101, 114, 105, 102, 121, 58, 32, 99, 104, 101,
   99, 107, 32, 97, 110, 32, 101, 120, 112, 111, 114, 116, 101, 100, 32, 101, 118, 105, 100, 101, 110,
   99, 101, 32, 100, 111, 99, 117, 109, 101, 110, 116, 32, 97, 103, 97, 105, 110, 115, 116, 32, 69,
   116, 104, 101, 114, 101, 117, 109, 32, 119, 105, 116, 104, 111, 117, 116, 10, 66, 65, 73, 70, 46,
   10, 10, 112, 111, 115, 105, 116, 105, 111, 110, 97, 108, 32, 97, 114, 103, 117, 109, 101, 110, 116,
   115, 58, 10, 32, 32, 101, 118, 105, 100, 101, 110, 99, 101, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
   32, 116, 104, 101, 32, 101, 118, 105, 100, 101, 110, 99, 101, 32, 74, 83, 79, 78, 32, 102, 105, 108,
   101, 32, 100, 111, 119, 110, 108, 111, 97, 100, 101, 100, 32, 102, 114, 111, 109, 32, 116, 104, 101,
   32, 114, 101, 99, 111, 114, 100, 10, 10, 111, 112, 116, 105, 111, 110, 115, 58, 10, 32, 32, 45, 104,
   44, 32, 45, 45, 104, 101, 108, 112, 32, 32, 32, 32, 32, 32, 32, 32, 32, 115, 104, 111, 119, 32, 116,
   104, 105, 115, 32, 104, 101, 108, 112, 32, 109, 101, 115, 115, 97, 103, 101, 32, 97, 110, 100, 32,
   101, 120, 105, 116, 10, 32, 32, 45, 45, 114, 112, 99, 32, 82, 80, 67, 32, 32, 32, 32, 32, 32, 32,
   32, 32, 32, 97, 110, 32, 69, 116, 104, 101, 114, 101, 117, 109, 32, 74, 83, 79, 78, 45, 82, 80, 67,
   32, 85, 82, 76, 32, 102, 111, 114, 32, 116, 104, 101, 32, 101, 118, 105, 100, 101, 110, 99, 101, 39,
   115, 32, 110, 101, 116, 119, 111, 114, 107, 44, 32, 111, 102, 10, 32, 32, 32, 32, 32, 32, 32, 32,
   32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 121, 111, 117, 114, 32, 99, 104, 111, 105, 99,
   101, 10, 32, 32, 45, 45, 112, 100, 102, 32, 80, 68, 70, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 116,
   104, 101, 32, 101, 120, 97, 99, 116, 32, 102, 105, 108, 101, 32, 121, 111, 117, 32, 116, 105, 109,
   101, 115, 116, 97, 109, 112, 101, 100, 58, 32, 105, 116, 115, 32, 98, 121, 116, 101, 115, 32, 97,
   114, 101, 32, 104, 97, 115, 104, 101, 100, 10, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
   32, 32, 32, 32, 32, 32, 32, 32, 104, 101, 114, 101, 44, 32, 110, 101, 118, 101, 114, 32, 111, 112,
   101, 110, 101, 100, 46, 32, 71, 105, 118, 101, 32, 97, 32, 110, 111, 110, 101, 109, 112, 116, 121,
   32, 112, 97, 116, 104, 46, 10, 32, 32, 45, 45, 115, 104, 97, 50, 53, 54, 32, 83, 72, 65, 50, 53, 54,
   32, 32, 32, 32, 110, 111, 110, 101, 109, 112, 116, 121, 32, 83, 72, 65, 45, 50, 53, 54, 32, 102,
   105, 110, 103, 101, 114, 112, 114, 105, 110, 116, 32, 105, 110, 32, 112, 108, 97, 99, 101, 32, 111,
   102, 32, 116, 104, 101, 32, 80, 68, 70, 10, 32, 32, 45, 45, 115, 105, 103, 110, 101, 114, 115, 32,
   83, 73, 71, 78, 69, 82, 83, 32, 32, 116, 104, 101, 32, 110, 101, 116, 119, 111, 114, 107, 39, 115,
   32, 115, 105, 103, 110, 101, 114, 32, 104, 105, 115, 116, 111, 114, 121, 32, 40, 71, 69, 84, 32, 47,
   118, 49, 47, 115, 105, 103, 110, 101, 114, 115, 41, 44, 32, 115, 97, 118, 101, 100, 32, 97, 115, 10,
   32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 74, 83, 79, 78,
   10, 32, 32, 45, 45, 115, 101, 97, 114, 99, 104, 45, 98, 97, 99, 107, 32, 78, 32, 32, 32, 32, 101,
   118, 105, 100, 101, 110, 99, 101, 32, 109, 97, 100, 101, 32, 98, 101, 102, 111, 114, 101, 32, 102,
   105, 110, 97, 108, 105, 116, 121, 58, 32, 98, 108, 111, 99, 107, 115, 32, 115, 101, 97, 114, 99,
   104, 101, 100, 32, 98, 101, 102, 111, 114, 101, 32, 116, 104, 101, 10, 32, 32, 32, 32, 32, 32, 32,
   32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 111, 110, 101, 32, 105, 116, 32, 110, 97,
   109, 101, 115, 44, 32, 102, 111, 114, 32, 97, 32, 114, 101, 112, 108, 97, 99, 101, 109, 101, 110,
   116, 32, 116, 114, 97, 110, 115, 97, 99, 116, 105, 111, 110, 32, 40, 100, 101, 102, 97, 117, 108,
   116, 32, 56, 44, 10, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32,
   32, 97, 116, 32, 109, 111, 115, 116, 32, 55, 50, 48, 48, 41, 10, 32, 32, 45, 45, 115, 101, 97, 114,
   99, 104, 45, 97, 104, 101, 97, 100, 32, 78, 32, 32, 32, 116, 104, 101, 32, 115, 97, 109, 101, 44,
   32, 97, 102, 116, 101, 114, 32, 105, 116, 32, 40, 100, 101, 102, 97, 117, 108, 116, 32, 54, 52, 44,
   32, 97, 116, 32, 109, 111, 115, 116, 32, 55, 50, 48, 48, 41, 10]

/-- independent.py:179 before `{where}`. -/
def notEvidenceA : List UInt8 :=
  [84, 104, 105, 115, 32, 105, 115, 32, 110, 111, 116, 32, 101, 118, 105, 100, 101, 110, 99, 101, 32,
   116, 104, 105, 115, 32, 99, 104, 101, 99, 107, 101, 114, 32, 99, 97, 110, 32, 114, 101, 97, 100, 58,
   32]  -- "This is not evidence this checker can read: "

/-- independent.py:179 after `{where}`. -/
def notEvidenceB : List UInt8 :=
  [32, 105, 115, 32, 110, 111, 116, 32, 97, 115, 32, 116, 104, 101, 32, 112, 114, 111, 116, 111, 99,
   111, 108, 32, 114, 101, 113, 117, 105, 114, 101, 115, 46]  -- " is not as the protocol requires."

/-- The one line of a refused run before the site's name. -/
def refusedA : List UInt8 :=
  [98, 97, 105, 102, 45, 118, 101, 114, 105, 102, 121, 45, 108, 101, 97, 110, 58, 32, 116, 104, 101,
   32, 80, 121, 116, 104, 111, 110, 32, 114, 101, 102, 101, 114, 101, 110, 99, 101, 32, 104, 97, 115,
   32, 110, 111, 32, 111, 117, 116, 99, 111, 109, 101, 32, 102, 111, 114, 32, 116, 104, 105, 115, 32,
   105, 110, 112, 117, 116, 32, 40]

/-- The one line of a refused run after the site's name. -/
def refusedB : List UInt8 :=
  [41]  -- ")"

/-- The note of independent.py:189 before the hash's digits (`chain.transaction_hash` holds `0x` and the digits). -/
def resentA : List UInt8 :=
  [32, 84, 104, 101, 32, 116, 114, 97, 110, 115, 97, 99, 116, 105, 111, 110, 32, 104, 97, 115, 104, 32,
   105, 115, 32, 100, 105, 102, 102, 101, 114, 101, 110, 116, 46, 32, 84, 104, 101, 32, 110, 101, 119,
   32, 104, 97, 115, 104, 32, 105, 115, 32, 48, 120]  -- " The transaction hash is different. The new hash is 0x"

/-- The note of independent.py:189 after the hash. -/
def resentB : List UInt8 :=
  [46]  -- "."

/-- The note of independent.py:191 before the block number. -/
def movedA : List UInt8 :=
  [32, 73, 116, 32, 109, 111, 118, 101, 100, 32, 116, 111, 32, 98, 108, 111, 99, 107, 32]  -- " It moved to block "

/-- The note of independent.py:191 after the block number. -/
def movedB : List UInt8 :=
  [32, 97, 102, 116, 101, 114, 32, 116, 104, 105, 115, 32, 102, 105, 108, 101, 32, 119, 97, 115, 32,
   109, 97, 100, 101, 59, 32, 116, 104, 101, 32, 100, 97, 116, 101, 32, 105, 115, 32, 116, 104, 97,
   116, 32, 98, 108, 111, 99, 107, 39, 115, 46]  -- " after this file was made; the date is that block's."

/-- The key `outcome` (protocol.py's alias). -/
def kOutcome : List UInt8 :=
  [111, 117, 116, 99, 111, 109, 101]  -- "outcome"

/-- The key `result` (protocol.py's alias). -/
def kResult : List UInt8 :=
  [114, 101, 115, 117, 108, 116]  -- "result"

/-- The key `document` (protocol.py's alias). -/
def kDocument : List UInt8 :=
  [100, 111, 99, 117, 109, 101, 110, 116]  -- "document"

/-- The key `commitment` (protocol.py's alias). -/
def kCommitment : List UInt8 :=
  [99, 111, 109, 109, 105, 116, 109, 101, 110, 116]  -- "commitment"

/-- The key `matches` (protocol.py's alias). -/
def kMatches : List UInt8 :=
  [109, 97, 116, 99, 104, 101, 115]  -- "matches"

/-- The key `chain` (protocol.py's alias). -/
def kChain : List UInt8 :=
  [99, 104, 97, 105, 110]  -- "chain"

/-- The key `evidenceReady` (protocol.py's alias). -/
def kEvidenceReady : List UInt8 :=
  [101, 118, 105, 100, 101, 110, 99, 101, 82, 101, 97, 100, 121]  -- "evidenceReady"

/-- The key `inputKind` (protocol.py's alias). -/
def kInputKind : List UInt8 :=
  [105, 110, 112, 117, 116, 75, 105, 110, 100]  -- "inputKind"

/-- The key `digestMatches` (protocol.py's alias). -/
def kDigestMatches : List UInt8 :=
  [100, 105, 103, 101, 115, 116, 77, 97, 116, 99, 104, 101, 115]  -- "digestMatches"

/-- The key `status` (protocol.py's alias). -/
def kStatus : List UInt8 :=
  [115, 116, 97, 116, 117, 115]  -- "status"

/-- The key `finality` (protocol.py's alias). -/
def kFinality : List UInt8 :=
  [102, 105, 110, 97, 108, 105, 116, 121]  -- "finality"

/-- The key `reason` (protocol.py's alias). -/
def kReason : List UInt8 :=
  [114, 101, 97, 115, 111, 110]  -- "reason"

/-- The key `checkedAt` (protocol.py's alias). -/
def kCheckedAt : List UInt8 :=
  [99, 104, 101, 99, 107, 101, 100, 65, 116]  -- "checkedAt"

/-- The key `chainId` (protocol.py's alias). -/
def kChainId : List UInt8 :=
  [99, 104, 97, 105, 110, 73, 100]  -- "chainId"

/-- The key `transactionHash` (protocol.py's alias). -/
def kTransactionHash : List UInt8 :=
  [116, 114, 97, 110, 115, 97, 99, 116, 105, 111, 110, 72, 97, 115, 104]  -- "transactionHash"

/-- The key `blockNumber` (protocol.py's alias). -/
def kBlockNumber : List UInt8 :=
  [98, 108, 111, 99, 107, 78, 117, 109, 98, 101, 114]  -- "blockNumber"

/-- The key `blockHash` (protocol.py's alias). -/
def kBlockHash : List UInt8 :=
  [98, 108, 111, 99, 107, 72, 97, 115, 104]  -- "blockHash"

/-- The key `provisionalTime` (protocol.py's alias). -/
def kProvisionalTime : List UInt8 :=
  [112, 114, 111, 118, 105, 115, 105, 111, 110, 97, 108, 84, 105, 109, 101]  -- "provisionalTime"

/-- The key `recordedTime` (protocol.py's alias). -/
def kRecordedTime : List UInt8 :=
  [114, 101, 99, 111, 114, 100, 101, 100, 84, 105, 109, 101]  -- "recordedTime"

/-- `null`. -/
def tNull : List UInt8 :=
  [110, 117, 108, 108]  -- "null"

/-- `true`. -/
def tTrue : List UInt8 :=
  [116, 114, 117, 101]  -- "true"

/-- `false`. -/
def tFalse : List UInt8 :=
  [102, 97, 108, 115, 101]  -- "false"

/-- `0x`. -/
def t0x : List UInt8 :=
  [48, 120]  -- "0x"

/-! ## The printed result (independent.py:184; `Spec.resultText`) -/

/-- The lowercase hexadecimal digits of `bs` (two per byte, high half first) in front of the
reversed `acc`: `hexEncode` as a loop (the recursive call is the last thing a step does). -/
def hexLoop : List UInt8 → List UInt8 → List UInt8
  | acc, [] => acc.reverse
  | acc, b :: bs => hexLoop (hexDigit (b % 16) :: hexDigit (b / 16) :: acc) bs

/-- `hexEncode bs`, computed by a loop. -/
def hexOf (bs : List UInt8) : List UInt8 := hexLoop [] bs

/-- `true` or `false` (`Spec.boolText`). -/
def boolText (b : Bool) : List UInt8 := if b then tTrue else tFalse

/-- A JSON string of ASCII text that needs no escape (`Spec.jstr`). -/
def jstr (b : List UInt8) : List UInt8 := [0x22] ++ b ++ [0x22]

/-- An optional value: `null`, or the text (`Spec.jopt`). -/
def jopt {α : Type} (f : α → List UInt8) : Option α → List UInt8
  | none => tNull
  | some x => f x

/-- One member line of an object nested `n` deep under `indent=1` (`Spec.member`). -/
def member (n : Nat) (k v : List UInt8) : List UInt8 :=
  List.replicate n 0x20 ++ jstr k ++ [0x3A, 0x20] ++ v

/-- The separator of two members: `,` and a line feed. -/
def sep : List UInt8 := [0x2C, 0x0A]

/-- `0x` and the digits of a hash, as a JSON string. -/
def hex0x (h : List UInt8) : List UInt8 := jstr (t0x ++ hexOf h)

/-- A decimal number as a JSON string (`chainId`, `blockNumber`). -/
def decStr (n : Nat) : List UInt8 := jstr (Time.decText n)

/-- A moment as a JSON string. -/
def timeStr (t : Moment) : List UInt8 := jstr (Time.jsonTime t)

/-- The value of `document`: `null`, or its two members. -/
def docText : Option DocumentResult → List UInt8
  | none => tNull
  | some d => [0x7B, 0x0A] ++ member 3 kInputKind (jstr d.inputKind.name) ++ sep ++
      member 3 kDigestMatches (boolText d.digestMatches) ++ [0x0A, 0x20, 0x20, 0x7D]

/-- The ten members of `chain`, one per line. -/
def chainText (c : ChainReport) : List UInt8 :=
  member 3 kStatus (jstr c.status.name) ++ sep ++
  member 3 kFinality (jstr c.finality.name) ++ sep ++
  member 3 kReason (jopt (fun x => jstr x.name) c.reason) ++ sep ++
  member 3 kCheckedAt (jopt timeStr c.checkedAt) ++ sep ++
  member 3 kChainId (jopt decStr c.chainId) ++ sep ++
  member 3 kTransactionHash (jopt hex0x c.transactionHash) ++ sep ++
  member 3 kBlockNumber (jopt decStr c.blockNumber) ++ sep ++
  member 3 kBlockHash (jopt hex0x c.blockHash) ++ sep ++
  member 3 kProvisionalTime (jopt timeStr c.provisionalTime) ++ sep ++
  member 3 kRecordedTime (jopt timeStr c.recordedTime)

end Render

open Render
/-- `json.dumps({"outcome": ..., "result": result.model_dump(by_alias=True, mode="json")},
indent=1)` (independent.py:184), without the newline that `print` adds: exactly the bytes of
`Spec.resultText` (Checker/ChainRequirements.lean; the key order of the models, `null`s, dates as
`YYYY-MM-DDTHH:MM:SSZ` with `.ffffff` only when the microseconds are not zero). -/
def resultJson (o : Outcome) (r : Report) : List UInt8 :=
  [0x7B, 0x0A] ++
  member 1 kOutcome (jstr o.name) ++ sep ++
  member 1 kResult ([0x7B, 0x0A] ++
    member 2 kDocument (docText r.document) ++ sep ++
    member 2 kCommitment ([0x7B, 0x0A] ++ member 3 kMatches (boolText r.commitment.matched) ++
      [0x0A, 0x20, 0x20, 0x7D]) ++ sep ++
    member 2 kChain ([0x7B, 0x0A] ++ chainText r.chain ++ [0x0A, 0x20, 0x20, 0x7D]) ++ sep ++
    member 2 kEvidenceReady (boolText r.evidenceReady) ++ [0x0A, 0x20, 0x7D]) ++
  [0x0A, 0x7D]

namespace Render

/-! ## The sentence on stderr (independent.py:181-193) -/

/-- `{date}` (independent.py:182-183): the recorded time, else the provisional time, as
`isoformat()` writes it, else `an unknown time`. -/
def dateText (r : Report) : List UInt8 :=
  match r.chain.recordedTime with
  | some t => Time.isoTime t
  | none =>
    match r.chain.provisionalTime with
    | some t => Time.isoTime t
    | none => unknownTime

/-- `{reason}` (independent.py:192): the reason code, else `commitment` when the commitment does
not match, else `evidence`. -/
def reasonText (r : Report) : List UInt8 :=
  match r.chain.reason with
  | some x => x.name
  | none => if r.commitment.matched then wordEvidence else wordCommitment

/-- `SAYS[said]` with `{date}` and `{reason}` filled in (independent.py:38-47, :192). -/
def saysText (o : Outcome) (r : Report) : List UInt8 :=
  match o with
  | .pdfConfirmed => saysPdfConfirmedA ++ dateText r ++ saysPdfConfirmedB
  | .digestConfirmed => saysDigestConfirmedA ++ dateText r ++ saysDigestConfirmedB
  | .confirmedNoFile => saysConfirmedNoFileA ++ dateText r ++ saysConfirmedNoFileB
  | .matchPending => saysMatchPending
  | .pending => saysPending
  | .processing => saysProcessing
  | .completing => saysCompleting
  | .mismatch => saysMismatch
  | .invalid => saysInvalidA ++ reasonText r ++ saysInvalidB
  | .unavailable => saysUnavailableA ++ reasonText r ++ saysUnavailableB

/-- `(EARLY if early else {}).get(said, SAYS[said])` (independent.py:186), filled in. -/
def earlyOrSays (early : Bool) (o : Outcome) (r : Report) : List UInt8 :=
  if early then
    match o with
    | .pending => earlyPendingA ++ dateText r ++ earlyPendingB
    | .matchPending => earlyMatchPendingA ++ dateText r ++ earlyMatchPendingB
    | .processing => earlyProcessing
    | _ => saysText o r
  else saysText o r

/-- `REASONS.get(reason)` (independent.py:54-64). -/
def reasonSentence : ChainReason → Option (List UInt8)
  | .blockTime => some reasonsBlockTime
  | .notLocated => some reasonsNotLocated
  | .usedBeforeWindow => some reasonsUsedBeforeWindow
  | .nonceUsedByUnreadableTransaction => some reasonsNonceUsedByUnreadableTransaction
  | .nonceUsedByOtherTransaction => some reasonsNonceUsedByOtherTransaction
  | .execution => some reasonsExecution
  | _ => none

/-- The sentence (independent.py:185-186): `FAILED_NOT_FINAL` for a failed transaction that is not
final (`execution` and the outcome `pending` or `match_pending`); else the reason's own sentence;
else, for a file whose raw `packageKind` is early (`Evidence.rawEarly`), the early sentence of
the outcome if it has one; else the outcome's sentence. -/
def sentence (e : Evidence) (o : Outcome) (r : Report) : List UInt8 :=
  match r.chain.reason with
  | some .execution =>
    match o with
    | .pending => failedNotFinal
    | .matchPending => failedNotFinal
    | _ => reasonsExecution
  | some x =>
    match reasonSentence x with
    | some t => t
    | none => earlyOrSays e.rawEarly o r
  | none => earlyOrSays e.rawEarly o r

/-- The note of independent.py:187-191 (`Spec.note`): only for a file whose raw `packageKind` is
early and a result with an inclusion; a changed hash wins over a changed height; a block replaced
at the same height gives no note. -/
def note (e : Evidence) (r : Report) : List UInt8 :=
  if e.rawEarly = true ∧ r.chain.finality ≠ .noInclusion then
    match r.chain.transactionHash, e.transaction, e.inclusion with
    | some h, some t, some inc =>
      if h ≠ t.hash then resentA ++ hexOf h ++ resentB
      else
        match r.chain.blockNumber with
        | some n => if Time.decText n ≠ inc.blockNumber then movedA ++ Time.decText n ++ movedB else []
        | none => []
    | _, _, _ => []
  else []

end Render

/-- The ending as the command shows it.
  - a result: exit code by the outcome (`exitOf`), stdout the JSON and a newline (independent.py:
    184), stderr the sentence, the note and a newline (:185-193);
  - not evidence: exit 1, nothing on stdout, the one sentence of :179 on stderr;
  - an argparse error: exit 2, nothing on stdout, the usage lines, `baif-verify: error: `, the
    message and a newline on stderr (argparse's `error`);
  - help: exit 0, the help on stdout, nothing on stderr;
  - refused: exit 1, nothing on stdout, one line naming the site on stderr (DIS-27). -/
def render : Ending → Rendered
  | .result e r =>
    let o := outcome r.toResult
    { exit := exitOf o, stdout := resultJson o r ++ [0x0A], stderr := sentence e o r ++ note e r ++ [0x0A] }
  | .notEvidence loc => { exit := 1, stdout := [], stderr := notEvidenceA ++ loc ++ notEvidenceB ++ [0x0A] }
  | .usage msg => { exit := 2, stdout := [], stderr := usageText ++ errorPrefix ++ msg ++ [0x0A] }
  | .help => { exit := 0, stdout := helpText, stderr := [] }
  | .refused why => { exit := 1, stdout := [], stderr := refusedA ++ why.name ++ refusedB ++ [0x0A] }

end Checker
