# VeriApps store texts: I Did It First checker

For the store listing of this repository. List it as a testnet version until the I Did It First website moves to mainnet.

Commit: `main` = `ed6fb4f0809f76c7ed9ca142bc607d6b5f5dc0c3`. The store's check (`local_validate`) passed on it: all 11 claims, two identical Linux builds.

## Metadata

| Field | Entry |
| --- | --- |
| App name | I Did It First: Ethereum timestamp checker |
| Version | (leave blank) |
| Tagline | Check a PDF's timestamp with an Ethereum node you trust. |
| Card summary | Compare a PDF’s fingerprint locally with saved evidence from I Did It First. Check the transaction and block time with a node you trust. |
| Category | Utilities |
| Type | Command-line tool |
| What kind of app is it? | a timestamp checker |
| Authors | Wojciech Aleksander Wołoszyn |
| Platforms | Linux (x86_64) only (`linux-x86_64`) |
| License | Apache License 2.0 (`Apache-2.0`) |

## About the app

Use your I Did It First evidence file (evidence.json) and PDF to check a timestamp without a wallet or the website. Choose an Ethereum node, a computer you trust to report transactions and block times.

By design, the command can read your clock, read the evidence and optional signer files you name, calculate the PDF’s fingerprint locally, ask your chosen node questions through curl and write reports and messages to the terminal (standard output and standard error). It saves no settings. The node can see your IP address and requests for the network number, blocks, receipts and the sender’s transaction count. The questions have no field for the PDF or its fingerprint. Keep the evidence private.

Look for pdf_confirmed and read result.chain.recordedTime. With honest replies and sound cryptography, a final PDF match is evidence those exact bytes existed by the block time. Exit 0 on a report can also mean a fingerprint match or a final record without a comparison. Sepolia is for tests only. A timestamp cannot establish authorship, priority, creation time or correctness.

Instead of a PDF, give --sha256 with 64 digits (0–9 or A–F, either case). After reading the evidence as JSON, the checker rejects a malformed or wrong-length selected fingerprint with exit 2 before asking the node. In a report, a different valid fingerprint gives mismatch and exit 1. Some errors give a message without a JSON report.

Early evidence can mix packageKind and inclusion.block_number. A provisional time can change if the transaction moves or is replaced. An unavailable result with reason pruned means a required receipt was missing. Try another trusted node.

Lean 4.36.0 checks eleven proofs about the checker’s own decisions. Expect warnings because the claims import definitions shared with the app. Tests exercise all ten report outcomes on a made-up network. You trust the node for time and finality (which blocks are settled), any signer history you supply and the cryptography. The proofs exclude the website, actual file and network operations, privacy, printing and the exit code your system receives.

Use a Linux x86-64 terminal with glibc, GNU MP (libgmp.so.10), curl and trusted system certificates. Follow the README to check the signed checksum, unpack with tar and gzip, and run ./baif-verify-lean --help. Keep the checksum to identify the build. There is no --version option.

## Screenshot

Sample output for a Sepolia test record:

![The checker confirming a PDF against a Sepolia test record](store-screenshot.png)
