import SPEC.Checker.Guarantees

namespace Checker.Guarantees

/-- Whenever the checker's logic reports a recorded time, it uses the
reported block's time, marks the result valid and final and gives no provisional time.
Of the last four replies it uses, the second is a successful receipt and the
third confirms the same transaction at the same position in the reported block.
The first and last both give a final block number at least as high as that block's,
with at most a one-block drop and matching identifiers if the number stays the same.
-/
theorem recordedTime : Specifications.recordedTime := sorry

/-- In a run with a report, the checker's logic treats “no block” as a provider
error and “no receipt” just after asking for the latest final block as a
provider error or “pruned” (receipt missing).
A reply that fails the format check stops further questions, as do these
provider errors — failed requests, node errors, wrong block numbers or receipt
identifiers and conflicts flagged against earlier replies.
Given those checked replies, the chain is unavailable with no recorded time
and the result is unavailable (code 2) or a fingerprint mismatch (code 1).
-/
theorem providerFailure : Specifications.providerFailure := sorry

end Checker.Guarantees
