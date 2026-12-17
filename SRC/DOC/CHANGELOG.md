# Changelog

## Unreleased

Changes since [5966e35](https://github.com/Beneficial-AI-Foundation/baif-verify-lean/commit/5966e359b8921c9b203db7cbbf2c82354b883edb).

* Reject a supplied fingerprint that does not decode to exactly 32 bytes
  with a usage error before contacting a provider. Valid fingerprints
  still produce a mismatch when they differ from the evidence.
* Use the decoded package kind and block number consistently, including
  early evidence that mixes camelCase and snake_case field names.
* Explain invalid JSON roots, incompatible package contents and failed
  file reads. Clarify what a missing receipt means.
* Separate executable code, specifications and proofs. Add primary claims
  for planned exit codes, report delivery and fingerprint comparisons.
  Preserve the other eight claims and group all eleven by topic.
* Keep provider history in the command session and pass input and output
  operations into the driver.
* Pin Lean and Mathlib 4.36.0, check explicit overrides and unsafe
  declarations during packaging, and add local proof and CLI regression
  checks. See the [build instructions](../../README.md#review-and-build).
