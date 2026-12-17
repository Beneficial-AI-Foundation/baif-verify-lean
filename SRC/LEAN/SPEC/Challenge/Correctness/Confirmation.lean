import SPEC.Checker.Guarantees

namespace Checker.Guarantees

/-- When the checker reports, exit code zero means exactly a confirmation, marked
in the machine-readable result as a matching PDF, a matching fingerprint or no
comparison (exactly when both document options were omitted).
Confirmation requires ready final or early evidence, a matching value hiding the
fingerprint, and a valid, final blockchain result with a recorded time.
We trust the program's file, network and output handling, your chosen Ethereum
computer's replies, SHA-256 and Keccak-256 fingerprints and ECDSA signature
checks.
-/
theorem confirmation : Specifications.confirmation := sorry

/-- For every report, the exit code prepared for your operating system is zero
exactly when the checker confirms the PDF, the fingerprint or the record alone.
We rely on the part of the program that prints the result to return that code.
-/
theorem plannedSuccess : Specifications.plannedSuccess := sorry

/-- If the verification finishes with a report, the checker returns that same
report for the same file contents, options, time and replies.
This requires accepted options, successful file reads and decoding, valid evidence
and signer inputs, and an allowed address whenever the checker asks a question.
We rely on the rest of the program to supply those inputs and show the result.
-/
theorem reportDelivered : Specifications.reportDelivered := sorry

end Checker.Guarantees
