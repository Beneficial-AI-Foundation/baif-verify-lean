# I Did It First: Ethereum timestamp checker

If you saved a timestamp from I Did It First or received one with a PDF,
use this command to check **one record** without the website, a wallet or
an account. It calculates a fingerprint (a short code derived from every
byte of the file) on your computer and compares it with the saved evidence.
You choose an Ethereum node, a computer that supplies information about
the transaction and the group of transactions called its block.

With trustworthy replies and sound cryptography, a final PDF match is
evidence that those exact bytes existed by the block time. Final means
the node says the block is settled. Check the network yourself before
relying on a date. **Sepolia and other test networks are for tests only.**
Do not use a timestamp to settle authorship or priority, determine creation
time or judge whether the contents are correct. Never base a legal or
financial decision on this result alone.

## Run on Linux x86-64

Linux x86-64 is the only download target. Use a terminal on a system like
Debian 12 with glibc, GNU MP (`libgmp.so.10`), a recent `curl` on your
command search path and trusted system certificates. The Debian packages
are `libc6`, `libgmp10`, `curl` and `ca-certificates`. The steps below
also use `coreutils`, `tar` and `gzip`. There is no graphical interface.
Checking a transaction needs access to a node on the network in the evidence.

In an empty directory, put the archive beside its checksum file.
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

Help uses the short name `baif-verify`. Run `./baif-verify-lean`.
`./baif-verify-lean --version` prints the program's version and the Lean
version it was built with. To identify the exact build, also keep the
download checksum.
Each run starts fresh. The command saves no settings or work. To uninstall,
keep your files and remove the unpacked program directory.

Use the saved `evidence.json` file (a text file of named values in the
I Did It First version 1 format). If you have a ZIP from **Download
evidence**, extract that file first. Keep the
original PDF exactly as it was. The Sepolia example below assumes both
files are in the program directory. Replace the example address with
that of a Sepolia node you trust.

```sh
./baif-verify-lean evidence.json --pdf document.pdf --rpc https://sepolia.drpc.org
echo "$?"
```

If you see `unavailable` with `pruned`, the node returned no receipt
for a transaction found in a block during a search or for the transaction
in the final check. That reply cannot tell you why the receipt is missing.
Retry later or ask another trusted node.

The required `--rpc` address is where the checker sends questions. The node
must accept Ethereum's JSON-RPC requests, including the `finalized` tag for
the latest settled block. Use `https://` with a lower-case host name,
without credentials or an explicit default port. The checker also accepts
some plain HTTP addresses, which offer no protection in transit. It tells
curl to bypass proxies and does not follow redirects.

### What the command can access

The command can read the clock, read the named evidence and optional signer
files, calculate the named PDF's SHA-256 fingerprint locally, ask the
chosen node questions through curl and write results and messages to the
two terminal output streams. It has no file-saving operation. This list
comes from the design of the program. The proofs do not guarantee privacy
or how curl and the operating system behave.

The requests ask for the network number (chain ID), blocks, transaction
receipts (including whether the transaction succeeded) and the sender's
transaction count at finality. They can include block numbers, transaction
identifiers and the sender's address. The node can see your IP address
and link these requests. The request format has no field for the PDF,
its fingerprint or the secret used to hide the fingerprint. Keep the
evidence private. It contains both the fingerprint and the secret.

### Options

* Use `--sha256` with the 64 hexadecimal digits of a fingerprint in place
  of `--pdf`. The digits are 0–9 and A–F. Omit both options to check the
  record alone. In an otherwise ordinary command, empty values such as
  `--pdf ""` or `--sha256=` give a usage error and exit 2 before the
  command reads a file or contacts a node. A later value cannot fix one.
  If you repeat `--sha256` with nonempty values, only the last is decoded.
  It must decode to 32 bytes. Either letter case works. You can put spaces
  between pairs of digits. After successfully reading the evidence as JSON,
  the command rejects a malformed, short, long or whitespace-only selection
  with exit 2 before checking evidence fields, reading any signer history
  or asking the node. A mismatch can still involve node requests.
* Add `--signers signers.json` for a trusted copy of the network's signer
  history. The checker takes the expected sender from the evidence. With
  this option it also requires a start date for that sender no later than
  the recorded time for a valid chain result. It ignores retirement dates.
  An empty path or a file containing just the JSON value `null` stops the
  check. You must establish the history's authenticity yourself.
* Early evidence may name a transaction that moved or was replaced.
  The date follows the transaction found. The search defaults to 8 blocks
  before and 64 after the stated block. Set `--search-back` and
  `--search-ahead` from 0 to 7200 each. Large searches can take time
  and memory. The node may need to serve old receipts and full blocks.
  Early reports use the decoded fields, so `packageKind` and
  `inclusion.block_number` can appear together. Use only one spelling per field.
* `--version` or `-V` must be the only argument. It prints the program's
  name, its version and the Lean version, then exits 0. With other
  arguments it is not recognized. The program's outer layer answers it
  before the checker's logic runs, so no claim covers it. The help does
  not list it.

Use dates like `2024-01-01T00:00:00Z` or `2024-01-01T01:00:00+01:00`.
Use an uppercase T and at most six fractional digits. For a final record
the stated block time must include an offset or Z and match the node's time.

## Read the result

Read `outcome` in the JSON report on standard output. The separate message
on standard error may describe the chain even when the fingerprint differs.
The exit code is the number shown by `echo "$?"` immediately after the
command. **Exit 0 can mean that no PDF was compared.** For a PDF check look
for `pdf_confirmed`. The table applies only when there is a report.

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

For a confirmed PDF use `result.chain.recordedTime` for the date. A date
alone can accompany a mismatch. A provisional time can change.
`checkedAt`, when present, comes from your clock. An early evidence file can
confirm later. A record backup cannot. Help, `--version`, bad arguments,
unreadable files and interrupted checks can exit without a JSON report.
Help and `--version` exit 0, usage errors (including an empty signer path
or a `null` signer file) exit 2 and other file or evidence refusals before
a report exit 1.
For a top-level object error, also check for empty or invalid field names.

A failed request, a missing required block or a conflict detected in the
node's answers makes the chain unavailable. A missing receipt in the
final check can give `pruned`. During a search an attempt may have no
receipt because it was replaced. The checker can keep looking. If a full
block search finds a matching transaction, it needs that receipt.

Treat “this same file then verifies” as advice to retry with the same evidence.
Even if the message predicts success or failure, a pending result cannot
guarantee the final outcome. A transaction can still move or be replaced.
A pending match needs a receipt and block that agree on the transaction's
position. A consistent final history can show a claim in the evidence
is false. A node that lies consistently can mislead the checker.

## What the proofs cover

**Proved in Lean 4.36.0** — the eleven [claims](SRC/LEAN/SPEC/Challenge.lean)
are about the checker's own logic. They describe what follows from the
inputs that reach it. Most apply when the logic produces a report.
They do not guarantee that a run will finish or that you will see that
report. The website is outside the proofs.

```text
Your files, clock, options          Your chosen Ethereum node
             |                              |
             v                              v
    File reader and system            curl and network
             |                              |
             +--------------+---------------+
               files, time, fingerprint, replies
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
                Outside the claims, the program
                prints the result and exits
```

| Topic | What the claims cover |
| --- | --- |
| [Confirmation](SRC/LEAN/SPEC/Challenge/Correctness/Confirmation.lean) | What a confirmation requires, how converting the exit code preserves success and when the command logic keeps a completed report unchanged. |
| [Evidence](SRC/LEAN/SPEC/Challenge/Correctness/Evidence.lean) | The evidence read, empty document options, PDF and supplied fingerprint comparisons, the signed transaction, agreement with final evidence and signer start dates. |
| [Provider](SRC/LEAN/SPEC/Challenge/Correctness/Provider.lean) | The last four replies behind a recorded time, missing blocks and receipts, and which bad replies stop further questions. |

**Tested** — the command-line tests exercise all ten outcomes with a
made-up network, including a replacement transaction. They also check
messages, rejected inputs and examples of which errors prevent requests.
Tests provide examples. They cannot guarantee how a real node will behave.

**What you still trust**

* For a confirmation the checker recomputes the commitment (the value
  recorded in place of the fingerprint) from the fingerprint and secret,
  checks the signature and looks for a successful receipt and matching
  block. The node must report finality covering that block before and
  after the check. You trust the node for the chain, time and finality.
  The checker does not independently establish which blocks the Ethereum
  network has accepted.
* You rely on SHA-256 and Keccak-256 for fingerprints and ECDSA for
  signatures. The eleven claims use the checker's own rules. Separate
  proofs compare its Keccak calculation with a written specification
  and study the mathematics behind signature recovery. The PDF comparison
  takes the fingerprint it receives as input. Agreement with the SHA-256
  standard is tested. No claim establishes the security of the cryptography.
* You trust the evidence for the expected network and sender, and any
  signer file for the history it gives. The program's outer layer supplies
  file contents, fingerprints, clock readings and replies after checking
  for conflicts. It must pass those inputs correctly and print and return
  the planned result. That whole process has no end-to-end proof.
* You rely on the rules written down in Lean, its proof checker, compiler,
  libraries and runtime, the build tools, operating system, hardware,
  curl and the software that protects HTTPS connections. No claim bounds
  total time or memory use.

## Review and build

The executable uses [CODE](SRC/LEAN/CODE) alone. The shared definitions and
[eleven statements](SRC/LEAN/SPEC/Checker/Guarantees.lean) in `SPEC` import
only implementation and specification modules. The corresponding
[proofs](SRC/LEAN/PROOF/Guarantees.lean) and supporting lemmas live in
`PROOF`. Only the separate Challenge declarations use `sorry`. They are
outside all three Lake libraries. Each claim and its proof name the same
property. Where a certificate shows only the name of a property, read the
matching definition in `SRC/LEAN/SPEC/Checker/Guarantees.lean` at that
commit. The local certifier's `report.json` also gives the expanded statement under
`comparator.audit.statements` in the `notation_free` field. Expect warnings
for the Challenge file and its three topics because they use shared
definitions from the app. These imports include no proofs of the claims.

With Git, elan (the Lean toolchain manager), Python 3 and the Linux
prerequisites above installed, run the following from the repository root.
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
server. They require permission to open a local socket.
See the [changelog](SRC/DOC/CHANGELOG.md) for changes to earlier behavior.

### Linux release checks

The [packaging script](SRC/packaging/linux/build.sh) needs the unpacked
Linux toolchain and the system libraries listed above, plus GNU binutils,
tar and gzip. It checks staged sources for explicit `unsafe`, `extern`
and `implemented_by` before compiling. The app sources also contain no
explicit `partial`, `opaque` or `@[csimp]` declarations. The guard checks
the first three constructs only. It does not audit imported libraries,
compiler substitutions or code generated by macros. The release build
does not need Mathlib.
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

Written by Wojciech Aleksander Wołoszyn. Copyright 2026 Beneficial AI Foundation.
Our code is licensed under
the [Apache License, Version 2.0](LICENSE). See the
[third-party notices](SRC/THIRD_PARTY_NOTICES.md) for other projects' terms.
