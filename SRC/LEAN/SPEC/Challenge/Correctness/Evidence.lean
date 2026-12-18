import SPEC.Checker.Guarantees

namespace Checker.Guarantees

/-- For every report the checker first reads the named evidence file and
interprets those contents under its version 1 rules, and any PDF path or
fingerprint argument contains text before the checker removes spaces from a
fingerprint.
After ordinary arguments with valid numbers, no conflicting document options and
no earlier help or empty document value, an empty PDF or fingerprint option, with
or without an equals sign, always gives a usage error, exit 2, no standard output
and no file or network action.
We trust file reads and, for confirmations, your chosen Ethereum computer's
replies, SHA-256 and Keccak-256 fingerprints and ECDSA signature checks.
-/
theorem evidenceBytes : Specifications.evidenceBytes := sorry

/-- If the checker accepts a PDF option and gives a report, the path contains text
and the second step gets that file's fingerprint.
The result is a mismatch exactly when this fingerprint differs from the one in the
evidence, in which case the machine-readable result says mismatch and the exit
code is 1.
We rely on the file reader and SHA-256 for the PDF fingerprint, and on your chosen
Ethereum computer's replies, Keccak-256 fingerprints and ECDSA signature checks
for the blockchain result.
-/
theorem pdfMismatch : Specifications.pdfMismatch := sorry

/-- When the checker accepts a fingerprint option in place of a PDF and gives
a report, it has decoded the selected value (the last if repeated) as exactly
32 bytes under its rules.
The result is a mismatch exactly when those bytes differ from the fingerprint in
the evidence.
We rely on the program that passes your options and evidence to the checker and
shows you its answer.
-/
theorem digestMismatch : Specifications.digestMismatch := sorry

/-- For every confirmation, the fingerprint and secret in the evidence reproduce
the value that hides the fingerprint, called the commitment.
The reported identifier is the Keccak-256 fingerprint of a signed Ethereum
transaction in the supported format (type 2) on the network named in the evidence
and report, carrying the commitment and sending zero value from the stated sender
to itself.
We trust file and network handling, your chosen Ethereum computer's replies,
SHA-256 and Keccak-256 fingerprints and ECDSA signature checks.
-/
theorem confirmedTransaction : Specifications.confirmedTransaction := sorry

/-- When the evidence is marked final and the report gives a valid blockchain
result, the transaction identifier, block number and block identifier in the
report match the evidence.
The block time in the evidence includes a time zone offset and gives the same
instant as the recorded time.
We rely on the program that reads files and contacts your chosen Ethereum
computer, that computer's answers, SHA-256 and Keccak-256 for fingerprints and
ECDSA for checking signatures.
-/
theorem finalEvidence : Specifications.finalEvidence := sorry

/-- If you specify a signer file and the report gives a valid blockchain result,
the checker read the file at the nonempty path it accepted.
Under the checker's file rules, at least one start time for the stated sender on
that network includes a time zone offset and is no later than the recorded time.
We rely on that file, the program that reads files and contacts your chosen
Ethereum computer, that computer's answers, SHA-256 and Keccak-256 for
fingerprints and ECDSA for checking signatures.
-/
theorem signerHistory : Specifications.signerHistory := sorry

end Checker.Guarantees
