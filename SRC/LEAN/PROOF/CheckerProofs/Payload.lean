/-
A theorem that re-uses theorems of the executable package's `Requirements.lean`, stated with a
Mathlib notion: `payload` is injective on 32-byte commitments.

Each requirement is a plain sentence, its source in this repository (file and line, or doc
section), then the Lean statement, proved.
-/
module

public import PROOF.Checker.Requirements
public import Mathlib.Data.Set.Function

public section

namespace Checker.Requirements

/-- Different 32-byte commitments have different payloads. `payload` answers a payload or a
refusal; on 32-byte commitments it always answers a payload (R1.3, `payload_ok_iff`), so equal
answers there are equal payloads. The hypotheses of `Set.InjOn` (both commitments of 32 bytes, equal
payloads) are met by any 32-byte commitment taken twice. -/
theorem payload_injOn : Set.InjOn payload {c : List UInt8 | c.length = 32} := by
  intro c₁ h₁ c₂ _ h
  obtain ⟨p, hp⟩ := (payload_ok_iff c₁).mpr h₁
  have hp₂ : payload c₂ = .ok p := by rw [← h]; exact hp
  have e₁ := parsePayload_payload c₁ p hp
  have e₂ := parsePayload_payload c₂ p hp₂
  rw [e₁] at e₂
  exact Except.ok.inj e₂

end Checker.Requirements
