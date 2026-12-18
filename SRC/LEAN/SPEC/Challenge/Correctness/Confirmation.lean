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

/-- For every report, converting the exit code to the 32-bit number prepared
for the operating system gives zero exactly when the checker confirms the
PDF, the fingerprint or the record alone.
We rely on the part of the program that prints the result to return that code.
-/
theorem plannedSuccess : Specifications.plannedSuccess := sorry

/-- If the core check finishes with a report, the command logic returns that
same report given the same options, file data, PDF fingerprint if supplied,
time and replies after the program checks them for conflicts.
This requires accepted options, successful file reads and decoding, valid evidence
and signer inputs, and an allowed address whenever the checker asks a question.
We rely on the rest of the program to supply those inputs and show the result.
-/
theorem reportDelivered : Specifications.reportDelivered := sorry

end Checker.Guarantees
