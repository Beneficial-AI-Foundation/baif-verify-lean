/-
What is proved about `Checker.sha256`: the digest has 32 bytes, for every message.

That `sha256` is SHA-256 is not proved here and cannot be: there is no specification in Lean to
prove it against. It is tested against published vectors (the top of `Checker/Sha256.lean`
says where).

A proof file: never linked into the WebAssembly module.
-/
module

public import CODE.Checker.Sha256

public section

namespace Checker

/-- The digest has 32 bytes: eight words of four bytes each, whatever the message. -/
theorem sha256_length (m : List UInt8) : (sha256 m).length = 32 := by
  simp [sha256, Sha256.stateBytes, Sha256.wordBytes]

end Checker
