import SPEC.Checker.Guarantees

namespace Checker.Guarantees

/-- For every report, the checker's logic first reads the supplied contents
of the named evidence file under its version 1 rules, and any selected PDF
name or fingerprint entry is nonempty before any spaces are removed.
An empty PDF name or fingerprint, with or without an equals sign, gives a
usage error (code 2), no normal output and no file or network request,
whatever follows.
This error rule assumes ordinary earlier arguments with no separate value
starting with a dash, any search counts written in 1 to 4,300 digits, no help
request, no empty document option and no mixing of PDF and fingerprint options.
-/
theorem evidenceBytes : Specifications.evidenceBytes := sorry

/-- When the checker's logic accepts a PDF option and produces a report, its
second request is for the fingerprint of the file at the nonempty path you gave.
It reports a mismatch exactly when the fingerprint it receives differs from
the one in the evidence, and then prepares a mismatch result with exit code 1.
You rely on the file reader to supply the right fingerprint.
-/
theorem pdfMismatch : Specifications.pdfMismatch := sorry

/-- If you give a fingerprint instead of a PDF and the checker's logic
accepts the options and produces a report, it has read the selected entry as a
complete fingerprint (32 bytes).
It reports a mismatch exactly when those bytes differ from the fingerprint
in the evidence.
-/
theorem digestMismatch : Specifications.digestMismatch := sorry

/-- Whenever the checker's logic confirms a record, the fingerprint and secret
in the evidence reproduce the commitment, the value that hides the fingerprint.
The transaction identifier in the report is the fingerprint (Keccak-256) of a
signed Ethereum transaction in the supported format (type 2) on the network
named in both the evidence and the report.
Under the checker's signature rules, the sender is the one named in the
evidence and the transaction carries the commitment back to that same
address with a transfer amount of zero.
-/
theorem confirmedTransaction : Specifications.confirmedTransaction := sorry

/-- If the evidence is marked final and the checker's logic reports a valid
blockchain result, the transaction identifier, block number and block identifier
in the report agree with the evidence.
The block time in the evidence includes a time zone offset and represents
the same instant as the recorded time in the report.
-/
theorem finalEvidence : Specifications.finalEvidence := sorry

/-- If the checker accepts a signer file option and its logic reports a valid
blockchain result, it received file contents for the nonempty path you gave.
Under the checker's rules, the file lists at least one start time for the
stated sender on that network that includes a time zone offset and falls
at or before the recorded time.
You must decide whether to trust that history.
-/
theorem signerHistory : Specifications.signerHistory := sorry

end Checker.Guarantees
