import SPEC.Checker.Guarantees

namespace Checker.Guarantees

/-- Any recorded time in a report is the reported block's time, with a valid,
final blockchain result and no provisional time.
In the last four replies, a successful receipt and the block agree on the
transaction's position, and the finality checks before and after them both cover
that block, with at most a one-block drop and matching identifiers at equal
heights.
We rely on the program that reads files and contacts your chosen Ethereum
computer, that computer's answers, SHA-256 and Keccak-256 for fingerprints and
ECDSA for checking signatures.
-/
theorem recordedTime : Specifications.recordedTime := sorry

/-- In a report, a missing block gives a provider error and a missing receipt just
after a finality check gives a provider error or “pruned”.
Replies that fail the checker's format rules stop questions immediately, as do
provider errors for failed requests, errors from your chosen computer, wrong block
numbers or receipt identifiers, and detected conflicts over blocks, receipts,
positions or replacements.
All leave the chain unavailable without a recorded time, yielding unavailable
(exit 2) or mismatch (exit 1), assuming the program supplies accurate replies and
history and, for confirmations, trusting your chosen Ethereum computer, SHA-256
and Keccak-256 fingerprints and ECDSA signature checks.
-/
theorem providerFailure : Specifications.providerFailure := sorry

end Checker.Guarantees
