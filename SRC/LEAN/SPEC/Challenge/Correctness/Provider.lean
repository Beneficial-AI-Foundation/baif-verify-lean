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

/-- For replies passed to the checker in a run with a report, a missing block
gives a provider error and a missing receipt just after a finality check gives
a provider error or “pruned” (a required receipt was missing).
Malformed replies, failed requests, node errors, wrong block numbers or
receipt identifiers and conflicts over blocks, receipts, positions or
replacements caught by the history check stop questions immediately.
All these cases leave the chain unavailable without a recorded time, yielding
unavailable (exit 2) or mismatch (exit 1), assuming the program supplies
the checked replies and history correctly.
-/
theorem providerFailure : Specifications.providerFailure := sorry

end Checker.Guarantees
