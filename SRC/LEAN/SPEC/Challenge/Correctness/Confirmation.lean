import SPEC.Checker.Guarantees

namespace Checker.Guarantees

/-- When the checker's logic produces a report, the exit code is zero exactly
for a confirmation, and the prepared result identifies each confirmation as a
matching PDF, a matching fingerprint or the record alone.
The report omits the comparison exactly when you supplied neither a PDF nor a fingerprint.
Confirmation requires final or early evidence marked ready, a match for the value
that hides the fingerprint, and a valid, final result with a recorded time based
on the replies supplied to the checker.
-/
theorem confirmation : Specifications.confirmation := sorry

/-- Converting a report's exit code to a 32-bit number for the operating
system cannot turn a mismatch, error or pending result into a success.
For every report, the checker's logic prepares zero for a confirmation and a
nonzero number for any other outcome.
This promise ends before the operating system receives the number.
-/
theorem plannedSuccess : Specifications.plannedSuccess := sorry

/-- If the main check finishes with a report, the checker's command logic
returns it unchanged given the same options, file data, time, fingerprint
if supplied and replies passed on after checking for conflicts.
This requires accepted options, successful file reads, valid evidence and an
allowed node address if questions are asked.
Any requested PDF fingerprint must be supplied, any typed fingerprint must
decode correctly and any signer file must contain readable data other than
“null” from which the checker can read any required start dates.
-/
theorem reportDelivered : Specifications.reportDelivered := sorry

end Checker.Guarantees
