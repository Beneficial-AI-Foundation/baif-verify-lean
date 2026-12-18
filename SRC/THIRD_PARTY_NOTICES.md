# Third-party notices

The checker's Apache 2.0 licence is in `LICENSE` at the top level of the
source repository and the unpacked Linux download. The paths under
`notices/` below are relative to this file in both places.

## Linux download

* [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
  includes the runtime and standard library. Copyright Microsoft Corporation
  and contributors. See `notices/Lean-Apache-2.0.txt`. The release's own
  list of bundled software is in `notices/Lean-bundled.txt`. It includes the
  LLVM licence with exceptions. The list covers the whole toolchain.
  We omitted one personal contact address from a copyright line.
  The attribution and licence terms are unchanged.
* [libuv 1.48.0](https://dist.libuv.org/dist/v1.48.0/) comes with Lean.
  See `notices/libuv-LICENSE.txt` and `notices/libuv-LICENSE-extra.txt`
  for the MIT licence and the other contributors' terms.
* The download uses the system's GNU C Library and
  [GNU MP](https://gmplib.org/) shared library. For GNU MP see
  `notices/LGPL-3` and `notices/GPL-3`. A compatible replacement for
  `libgmp.so.10` can be used without rebuilding the checker. Lake's
  ordinary local build links the toolchain's static GNU MP instead.
* [curl](https://curl.se/) runs as a separate system command. You supply it
  and the trusted certificates. No copy is in the download.

## Proofs

* [Mathlib](https://github.com/leanprover-community/mathlib4/tree/v4.36.0)
  and its dependencies are used to check proofs. The source manifest pins
  them. See `notices/Mathlib-Apache-2.0.txt`.
* The Lean FIPS 202 specification comes from
  [Microsoft SymCrypt](https://github.com/microsoft/SymCrypt/tree/c2e575ace0ea4b6b7a4184c1f19b81d1d5b2b5be/SymCRust/lean/Spec).
  Copyright (c) Microsoft Corporation. All rights reserved. The two source
  headers describe the changes. The MIT licence is in
  `SRC/LEAN/PROOF/CheckerProofs/Fips202/LICENSE.txt` from the repository root and
  `notices/SymCrypt-MIT.txt` in the download.
* Twenty prime factors used as hints in the primality certificates also
  occur in `WellKnownPrime/Data.lean` in Beneficial-AI-Foundation/well-known-primes
  at `f089a64`. The numbers came from that list. No licence was found there.
  The proofs in `Secp256k1Primes.lean` check the factors and their primality.
