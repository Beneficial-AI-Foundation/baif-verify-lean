# I Did It First: Ethereum timestamp checker

Use this command to check **one timestamp** from I Did It First. It hashes
a PDF on your computer, compares the fingerprint with the evidence file
and asks one Ethereum node about the transaction and its block. You choose
and trust that node. You can check a saved record without the website,
a wallet or an account.

A final PDF match is evidence that those exact bytes existed by the block time.
It says nothing about authorship, priority, the file's creation time or
the correctness of its contents. **Sepolia and other test network records
are tests only.** Check the network yourself before relying on a date.

## Run on Linux x86-64

You need glibc, GNU MP (`libgmp.so.10`), a recent curl on PATH and trusted
system certificates. On Debian 12 the packages are `libc6`, `libgmp10`,
`curl` and `ca-certificates`. Use tar and gzip to unpack the download.
The only download target is Linux x86-64.

Check the archive before unpacking it. Put the checksum file beside it.
For a VeriApps release, check the signature on `SHA256SUMS` with the
trusted release key, then run `sha256sum -c --ignore-missing SHA256SUMS`.
For a test package, run
`sha256sum -c baif-verify-lean-linux-x86_64.tar.gz.sha256`.
The line for the archive must say `OK`. Compare its SHA-256 with the
value on the release page or the one the test organiser gave you.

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
If you see `unavailable` with `pruned`, the node returned no receipt
for a transaction found in a block during a search or for the transaction
in the final check. That reply cannot tell you why the receipt is missing.
Retry later or ask another trusted node.

Replace the file names and use a provider on the network in the evidence.
The node must accept Ethereum JSON-RPC
requests including the `finalized` block tag. Use a lower-case HTTPS address
without credentials. The command does not follow redirects or use a proxy.

The PDF stays on your device. The node can see your IP address and the
transactions you ask about. Keep your evidence private. It contains the
fingerprint and the secret value used to hide it on the chain.

The checker asks only for the chain ID, blocks, transaction receipts
and the sender's transaction count at finality. It uses block numbers,
transaction hashes and the sender's address from the evidence or earlier
replies. It hashes the PDF locally. The PDF, fingerprint and secret are
never request fields. This describes the code. The eleven claims do not
guarantee privacy or how curl runs.

* Use `--sha256` with the 64 hexadecimal digits of a fingerprint in place
  of `--pdf`. Omit both to check the record alone. Empty values such as
  `--pdf ""` or `--sha256=` give a usage error and exit 2 before the
  command reads a file or contacts a node. A later value cannot fix one.
  If you repeat `--sha256` with nonempty values, only the last is decoded.
  It must decode to 32 bytes. Uppercase and lowercase
  hexadecimal digits and spaces between complete byte pairs are accepted.
  After reading the evidence JSON the command rejects a malformed, short,
  long or whitespace-only selection with exit 2 before reading any signer
  history or asking the node.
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
  Early reports use the decoded fields, so `packageKind` and
  `inclusion.block_number` can appear together. Use only one spelling per field.

Use dates like `2024-01-01T00:00:00Z` or `2024-01-01T01:00:00+01:00`.
Use an uppercase T and at most six fractional digits. For a final record
the stated block time must include an offset or Z and match the node's time.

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
files and interrupted checks can exit without a JSON report. Help exits 0,
usage errors exit 2 and file or evidence errors before a report exit 1.
For a top-level object error, also check for empty or invalid field names.

A failed request, a missing required block or a conflict detected in the
node's answers makes the chain unavailable. A missing receipt in the
final check can give `pruned`. During a search an attempt may have no
receipt because it was replaced. The checker can keep looking. If a full
block search finds a matching transaction, it needs that receipt.

Treat “this same file then verifies” as advice to retry with the same file.
A pending result guarantees neither finality nor successful execution.
A pending match needs a receipt and block that agree on the transaction's
position. A consistent final history can show a claim in the evidence
is false. A node that lies consistently can mislead the checker.

## What the proofs cover

The eleven [claims](SRC/LEAN/SPEC/Challenge.lean) describe decisions the
checker makes given its inputs. **The website is unverified.** The diagram
shows where the checker depends on software and information outside the
proved decisions.

```text
Your files, clock, options          Your chosen Ethereum node
             |                              |
             v                              v
    Native shell and OS               curl and TLS
             |                              |
             +---- bytes, time, hash, replies
                            |
                            v
          +-------------------------------------+
          | Lean checker                        |
          | Read evidence and check transaction |
          | Compare fingerprints and replies    |
          | Choose report, time and exit code   |
          +-------------------------------------+
                            |
                            v
              Native shell writes the report
              and returns the planned exit code
```

| Topic | What the claims cover |
| --- | --- |
| [Confirmation](SRC/LEAN/SPEC/Challenge/Correctness/Confirmation.lean) | When a report confirms, when the planned 32-bit exit code is zero and when a completed check returns its report. |
| [Evidence](SRC/LEAN/SPEC/Challenge/Correctness/Evidence.lean) | Evidence bytes and empty options, PDF and supplied fingerprint comparisons, signed transaction, agreement with final evidence and signer start dates. |
| [Provider](SRC/LEAN/SPEC/Challenge/Correctness/Provider.lean) | The recorded time, missing data and which bad replies stop further questions. |

* The checker recomputes the commitment from the fingerprint and secret,
  checks the signature and looks for a successful receipt and matching
  block. The node must report finality covering that block before and
  after the check. You trust the node for the chain, time and finality.
  The checker does not run Ethereum consensus.
* You rely on SHA-256 and Keccak-256 for fingerprints and ECDSA for
  signatures. The proofs use a transcription of the Keccak specification
  and mathematical definitions of the signature curve. They do not
  establish the security of the cryptography.
* The native shell supplies bytes, file digests, time and replies. The
  report and exit claims assume successful input and output where required.
  Trust the Lean kernel, compiler, runtime, build tools, operating system,
  curl and TLS. No proof guarantees a time or memory limit.

## Review and build

The executable uses [CODE](SRC/LEAN/CODE) alone. The shared definitions and
[eleven statements](SRC/LEAN/SPEC/Checker/Guarantees.lean) in `SPEC` import
only implementation and specification modules. The corresponding
[proofs](SRC/LEAN/PROOF/Guarantees.lean) and supporting lemmas live in
`PROOF`. Only the separate Challenge declarations use `sorry`. They are
outside all three Lake libraries. Each claim and its proof name the same
property. To read a claim shown as `Specifications.x`, look up `def x` in
`SRC/LEAN/SPEC/Checker/Guarantees.lean` at the certified commit. The local
certifier's `report.json` also gives the expanded statement under
`comparator.audit.statements` in the `notation_free` field. Expect warnings
that the Challenge imports the shared definitions.

With Git and elan installed, run the following from the repository root.
The first build needs Lean 4.36.0, the pinned Mathlib dependencies and their
compiled files. Fetching these requires network access unless cached.

```sh
(cd SRC/LEAN && lake exe cache get && lake build)
sh SRC/TEST/check-proofs.sh
sh SRC/TEST/guard.sh
python3 SRC/TEST/test_cli.py
```

The proof script compares each of the eleven claims and proofs with its
shared property in separate Lean processes. It checks the axioms used by
those eleven proofs. Expect placeholder warnings only
when checking the Challenge. The [CLI tests](SRC/TEST/test_cli.py) use
Python 3, curl, a [fixed fixture](SRC/TEST/fixture.json) and a local
server. They exercise all ten outcomes without a live Ethereum node.
See the [changelog](SRC/DOC/CHANGELOG.md) for changes to earlier behavior.

### Linux release checks

The [packaging script](SRC/packaging/linux/build.sh) needs the unpacked
Linux toolchain and the system libraries listed above, plus GNU binutils,
tar and gzip. It checks staged sources for explicit `unsafe`, `extern`
and `implemented_by` before compiling. It does not need Mathlib.
Use the same toolchain, machine and release timestamp to compare two builds.

```sh
export SOURCE_DATE_EPOCH=$(git log -1 --format=%ct)
lean_dir=$(cd SRC/LEAN && lean --print-prefix)
work=$(mktemp -d)
archive=baif-verify-lean-linux-x86_64.tar.gz
sh SRC/packaging/linux/build.sh "$lean_dir" "$work" "$work/first"
sh SRC/packaging/linux/build.sh "$lean_dir" "$work" "$work/second"
cmp "$work/first/$archive" "$work/second/$archive"
tar -xzf "$work/first/$archive" -C "$work"
python3 SRC/TEST/test_cli.py --binary "$work/baif-verify-lean/baif-verify-lean"
sha256sum "$work/first/$archive"
```

Before relying on a published build, verify the release certificate for
the exact source commit, compare its eleven claims with the Challenge,
and match the downloaded archive's SHA-256 to the signed release manifest.
A local build and proof check alone cannot establish that association.

## Licence

Copyright 2026 Beneficial AI Foundation. Our code is licensed under
the [Apache License, Version 2.0](LICENSE). See the
[third-party notices](THIRD_PARTY_NOTICES.md) for other projects' terms.
