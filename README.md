# I Did It First: Ethereum timestamp checker

Use this command to check **one timestamp** from I Did It First. It hashes
a PDF on your computer, compares the fingerprint with the evidence file
and asks one Ethereum node about the transaction and its block. You choose
and trust that node. You can check a saved record without the website,
a wallet or an account.

A match is evidence that those exact bytes existed by the block time.
It says nothing about authorship, priority, the file's creation time or
the correctness of its contents. **Sepolia and other test network records
are tests only.** Check the network yourself before relying on a date.

## Run on Linux x86-64

You need glibc, GNU MP (`libgmp.so.10`), a recent curl on PATH and trusted
system certificates. On Debian 12 the packages are `libc6`, `libgmp10`,
`curl` and `ca-certificates`. Use tar and gzip to unpack the download.
The only download target is Linux x86-64.

Check the archive before you unpack it. Keep it in one directory with the
checksum file published next to it. For a VeriApps release that file is
`SHA256SUMS`: run `sha256sum -c --ignore-missing SHA256SUMS`. For a test
package it is the `.sha256` file: run
`sha256sum -c baif-verify-lean-linux-x86_64.tar.gz.sha256`. The line for
the archive must say `OK`. Also compare its SHA-256 with the one on the
page you downloaded from.

```sh
tar -xzf baif-verify-lean-linux-x86_64.tar.gz
cd baif-verify-lean
./baif-verify-lean --help
```

Help uses the short name `baif-verify`. Run `./baif-verify-lean`. There is
no `--version` option. Keep the download checksum to identify the build.

On the record page choose **Download evidence**. Extract `evidence.json`
from the ZIP. Keep the original PDF exactly as it was. For a Sepolia test,
put the JSON and PDF in this directory and run

```sh
./baif-verify-lean evidence.json --pdf document.pdf --rpc https://sepolia.drpc.org
echo "$?"
```

For Sepolia, try Tenderly next with `--rpc https://sepolia.gateway.tenderly.co`.
`unavailable` with `pruned` means this node no longer has that old data: try another node.

Replace the file names and use a provider on the network in the evidence.
The node must accept Ethereum JSON-RPC
requests including the `finalized` block tag. Use a lower-case HTTPS address
without credentials. The command does not follow redirects or use a proxy.

The PDF stays on your device. The node can see your IP address and the
transactions you ask about. Keep your evidence private. It contains the
fingerprint and the secret value used to hide it on the chain. The command
asks the node only for the chain ID, blocks, transaction receipts and the
sender's transaction count. It never sends the PDF, its fingerprint or the
secret value. No claim proves this. It follows from the code: the PDF is
only hashed on your computer, and each request is built from the
evidence's transactions and sender, block numbers and the node's earlier
answers. The curl settings above are set by the input and output code,
which no proof covers.

* Use `--sha256` with the 64 hexadecimal digits of a fingerprint in place
  of `--pdf`. Omit both to check the record alone. Empty values such as
  `--pdf ""` or `--sha256=` give a usage error and exit 2 before the
  command reads a file or contacts a node. A later value cannot fix one.
* Add `--signers signers.json` for a trusted copy of the network's signer
  history. This checks when the sender became active. It ignores retirement
  dates. An empty path or JSON `null` stops the check. The command cannot
  authenticate the history. Without this option it takes the expected
  sender from the evidence. It still checks the transaction signature.
* Early evidence may name a transaction that moved or was replaced.
  The date follows the transaction found. The search defaults to 8 blocks
  before and 64 after the stated block. Set `--search-back` and
  `--search-ahead` from 0 to 7200 each. Large searches can take time
  and memory. The node may need to serve old receipts and full blocks.

## Read the result

Read the JSON `outcome` on standard output and the explanation on standard
error. **Exit 0 can mean that no PDF was compared.** For a PDF check look
for `pdf_confirmed`. These codes apply when the command gives a report.

| Exit | Outcome | Meaning |
| --- | --- | --- |
| 0 | `pdf_confirmed` | The PDF fingerprint matches and the record is final. |
| 0 | `digest_confirmed` | The supplied fingerprint matches a final record. |
| 0 | `confirmed_no_file` | Final record. No PDF or fingerprint was supplied. |
| 1 | `mismatch` | The fingerprint differs, even if the node also failed. |
| 1 | `invalid` | The evidence failed a check. Read the reason. |
| 2 | `match_pending` or `pending` | Included but still waiting for finality. |
| 2 | `processing` or `completing` | Check again later or get completed evidence. |
| 2 | `unavailable` | Could not check. Try again or use another trusted node. |

Use `result.chain.recordedTime` for the date. A provisional time can
change. `checkedAt` comes from your clock. An early evidence file can
confirm later. A record backup cannot. Help, bad arguments, unreadable
files and interrupted checks can exit without a JSON report.

A failed request, a missing required block or a conflict detected in the
node's answers makes the chain unavailable. A missing receipt during the
final check alone gives `pruned`. During a search an attempt may have no
receipt because it was replaced. The checker can keep looking. A pending
match needs a receipt and block that agree on the transaction's position.
A consistent final history can show a claim in the evidence is false.
A node that lies consistently can mislead the checker.

## What the proofs cover

The Lean proofs concern the checker's own decision code. **The website is
unverified.** The eight claims in the source file `SRC/LEAN/SPEC/Challenge.lean`
cover confirmation, PDF comparison, the recorded time, the signed
transaction, agreement with final evidence, signer start dates, evidence
and option handling, and specific provider failures.

* The checker recomputes the commitment from the fingerprint and secret,
  checks the signature and looks for a successful receipt and matching
  block. The node must report finality covering that block both before
  and after the check. The checker trusts the node for the chain, time
  and finality. It does not run Ethereum consensus.
* The claims import `Checker.CommandFacts` and share the program's
  definitions, including the parser and rules for conflicting replies.
  Read those definitions with the claims. The library proves the same
  statements in `Checker.Guarantees`. The Challenge does not import it.
* The recorded examples and comparisons with Python run in the main
  repository. They use made-up records. Agreement on every input is
  unproved. SHA-256 is tested against known answers. Hashing in chunks
  is proved equivalent to hashing the bytes together.
* Trust SHA-256, Keccak-256 and ECDSA. The proofs use a transcription of
  the Keccak specification and mathematical definitions of the signature
  curve. They do not establish the security of the cryptography.
* Trust the Lean kernel, compiler and runtime, the build tools, operating
  system, clock, curl and TLS. The native shell supplies bytes, digests
  and replies and prints the result. That input and output is tested.
  No proof guarantees a time or memory limit.

## Build from source

With Git and elan installed, run these commands from the repository
root. The first build needs the Lean 4.35.0 toolchain, the pinned
Mathlib packages and their compiled files. Fetching these needs network
access unless they are already available.

```sh
cd SRC/LEAN
lake exe cache get
lake build
lake env lean -R SPEC SPEC/Challenge.lean
.lake/build/bin/baif-verify-lean --help
```

The Linux packaging script builds just the command with an installed
Lean toolchain. It needs no Mathlib.

## Licence

Copyright 2026 Beneficial AI Foundation. Our code is licensed under
the [Apache License, Version 2.0](LICENSE). See the
[third-party notices](THIRD_PARTY_NOTICES.md) for other projects' terms.
