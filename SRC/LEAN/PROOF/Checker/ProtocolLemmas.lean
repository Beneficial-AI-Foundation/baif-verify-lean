/-
Lemmas about `commitment`, `payload` and `parsePayload` (Checker/Protocol.lean). The
requirements of `Checker/Requirements.lean` about these functions are proved here.

A proof file: never linked into the WebAssembly module.
-/
module

public import CODE.Checker.Protocol
public import PROOF.Checker.Lemmas
public import PROOF.Checker.Sha256Lemmas
public import PROOF.Checker.TypesLemmas

public section

namespace Checker

/-! ## Results can be compared

Lean's core has no decision procedure for the equality of two `Except` values. The examples
need one: `decide +kernel` evaluates it. -/

/-- Two results are equal exactly when both are `.ok` with equal values or both are `.error`
with equal reasons. -/
instance exceptDecidableEq {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun

/-! ## payload -/

/-- What `payload` returns when it succeeds, and when it does. -/
theorem payload_eq_ok {c p : List UInt8} (h : payload c = .ok p) :
    c.length = 32 ∧ p = payloadPrefix ++ hexEncode c := by
  unfold payload at h
  split at h
  · next hc => exact ⟨hc, (Except.ok.inj h).symm⟩
  · cases h

theorem payload_of_length {c : List UInt8} (h : c.length = 32) :
    payload c = .ok (payloadPrefix ++ hexEncode c) := by
  simp [payload, h]

theorem payload_ok_iff (c : List UInt8) : (∃ p, payload c = .ok p) ↔ c.length = 32 :=
  ⟨fun ⟨_, h⟩ => (payload_eq_ok h).1, fun h => ⟨_, payload_of_length h⟩⟩

theorem payload_error_iff (c : List UInt8) : payload c = .error .encoding ↔ c.length ≠ 32 := by
  unfold payload
  split <;> simp_all

theorem payload_length {c p : List UInt8} (h : payload c = .ok p) : p.length = 81 := by
  obtain ⟨hc, rfl⟩ := payload_eq_ok h
  simp [hexEncode_length, hc, payloadPrefix]

/-- Both hexadecimal digits of a byte are ASCII. -/
theorem hexDigit_lt (b : UInt8) : hexDigit (b / 16) < 128 ∧ hexDigit (b % 16) < 128 :=
  forall_uint8 (P := fun b => hexDigit (b / 16) < 128 ∧ hexDigit (b % 16) < 128)
    (by decide +kernel) b

theorem hexEncode_lt (c : List UInt8) : ∀ x ∈ hexEncode c, x < 128 := by
  induction c with
  | nil => simp [hexEncode]
  | cons b bs ih =>
    intro x hx
    simp only [hexEncode, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact (hexDigit_lt b).1
    · exact (hexDigit_lt b).2
    · exact ih x hx

theorem payloadPrefix_lt : ∀ x ∈ payloadPrefix, x < 128 := by decide

theorem payload_ascii {c p : List UInt8} (h : payload c = .ok p) : ∀ x ∈ p, x < 128 := by
  obtain ⟨_, rfl⟩ := payload_eq_ok h
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact payloadPrefix_lt x hx
  · exact hexEncode_lt c x hx

/-! ## parsePayload -/

/-- What `parsePayload` accepts, in terms of its three steps. -/
theorem parsePayload_eq_ok {b c : List UInt8} (h : parsePayload b = .ok c) :
    b.length = 81 ∧ ∃ rest, dropPrefix payloadPrefix b = some rest ∧ hexDecode rest = some c := by
  unfold parsePayload at h
  split at h
  · next hlen =>
    split at h
    · next rest hrest =>
      split at h
      · next c' hc => cases h; exact ⟨hlen, rest, hrest, hc⟩
      · cases h
    · cases h
  · cases h

theorem parsePayload_payload {c p : List UInt8} (h : payload c = .ok p) :
    parsePayload p = .ok c := by
  obtain ⟨hc, rfl⟩ := payload_eq_ok h
  have hl : (payloadPrefix ++ hexEncode c).length = 81 := by
    simp [hexEncode_length, hc, payloadPrefix]
  simp [parsePayload, hl, dropPrefix_append, hexDecode_hexEncode]

theorem payload_of_parsePayload {b c : List UInt8} (h : parsePayload b = .ok c) :
    payload c = .ok b := by
  obtain ⟨hlen, rest, hrest, hc⟩ := parsePayload_eq_ok h
  have hb : b = payloadPrefix ++ hexEncode c := by
    rw [eq_append_of_dropPrefix _ _ _ hrest, hexEncode_of_hexDecode _ _ hc]
  have h32 : c.length = 32 := by
    rw [hb, List.length_append, hexEncode_length] at hlen
    simp [payloadPrefix] at hlen
    omega
  rw [payload_of_length h32, hb]

theorem parsePayload_error {b : List UInt8} {r : EvidenceReason} (h : parsePayload b = .error r) :
    r = .payload := by
  unfold parsePayload at h
  split at h
  · split at h
    · split at h
      · cases h
      · cases h; rfl
    · cases h; rfl
  · cases h; rfl

/-! ## commitment -/

theorem commitment_eq_ok {d o c : List UInt8} (h : commitment d o = .ok c) :
    d.length = 32 ∧ o.length = 32 ∧ c = sha256 (preimage o d) := by
  unfold commitment at h
  split at h
  · next hl => exact ⟨hl.2, hl.1, (Except.ok.inj h).symm⟩
  · cases h

theorem commitment_of_length {d o : List UInt8} (hd : d.length = 32) (ho : o.length = 32) :
    commitment d o = .ok (sha256 (preimage o d)) := by
  simp [commitment, hd, ho]

theorem commitment_ok_iff (d o : List UInt8) :
    (∃ c, commitment d o = .ok c) ↔ d.length = 32 ∧ o.length = 32 :=
  ⟨fun ⟨_, h⟩ => ⟨(commitment_eq_ok h).1, (commitment_eq_ok h).2.1⟩,
   fun h => ⟨_, commitment_of_length h.1 h.2⟩⟩

theorem commitment_error_iff (d o : List UInt8) :
    commitment d o = .error .encoding ↔ ¬(d.length = 32 ∧ o.length = 32) := by
  unfold commitment
  split
  · next h => simp [h.1, h.2]
  · next h => simp only [true_iff]; exact fun h' => h ⟨h'.2, h'.1⟩

theorem commitment_length {d o c : List UInt8} (h : commitment d o = .ok c) : c.length = 32 := by
  obtain ⟨_, _, rfl⟩ := commitment_eq_ok h
  exact sha256_length _

/-- Two preimages of equal openings' lengths are equal only for the same opening and digest. -/
theorem preimage_inj {o d o' d' : List UInt8} (hl : o.length = o'.length)
    (h : preimage o d = preimage o' d') : o = o' ∧ d = d' := by
  unfold preimage at h
  rw [List.append_assoc, List.append_assoc] at h
  exact List.append_inj (List.append_cancel_left h) hl

theorem collision_of_same_commitment {d o d' o' c : List UInt8}
    (h : commitment d o = .ok c) (h' : commitment d' o' = .ok c) (hne : (d, o) ≠ (d', o')) :
    preimage o d ≠ preimage o' d' ∧ sha256 (preimage o d) = sha256 (preimage o' d') := by
  obtain ⟨_, ho, hc⟩ := commitment_eq_ok h
  obtain ⟨_, ho', hc'⟩ := commitment_eq_ok h'
  refine ⟨fun heq => ?_, hc.symm.trans hc'⟩
  obtain ⟨rfl, rfl⟩ := preimage_inj (ho.trans ho'.symm) heq
  exact hne rfl

/-! ## The bytes of the two formats

The byte lists of Checker/Protocol.lean against the strings of the Python reference, and the
payload and the commitment written out without the helpers `hexEncode` and `preimage`. -/

theorem hexEncode_eq_flatMap (c : List UInt8) :
    hexEncode c = c.flatMap fun b => [hexDigit (b / 16), hexDigit (b % 16)] := by
  induction c with
  | nil => rfl
  | cons b bs ih => simp [hexEncode, ih]

/-- A payload is the prefix, then two hexadecimal digits for each byte of the commitment, the
high half first. -/
theorem payload_eq {c p : List UInt8} (h : payload c = .ok p) :
    p = payloadPrefix ++ c.flatMap fun b => [hexDigit (b / 16), hexDigit (b % 16)] := by
  rw [← hexEncode_eq_flatMap]
  exact (payload_eq_ok h).2

/-- The prefix is the ASCII of the Python's `PAYLOAD_PREFIX`. -/
theorem payloadPrefix_ascii : asciiBytes "BAIF-TS:blind:v1:" = some payloadPrefix := by
  decide +kernel

/-- The sixteen hexadecimal digits are the ASCII of `0123456789abcdef`: lowercase. -/
theorem hexDigit_ascii :
    asciiBytes "0123456789abcdef" =
      some ((List.range 16).map fun n => hexDigit (UInt8.ofNat n)) := by
  decide +kernel

/-- A commitment is the SHA-256 of the domain, then the opening, then the digest. -/
theorem commitment_eq {d o c : List UInt8} (h : commitment d o = .ok c) :
    c = sha256 (domain ++ o ++ d) :=
  (commitment_eq_ok h).2.2

/-- The domain is the ASCII of the Python's `DOMAIN`, which ends in a zero byte. -/
theorem domain_ascii : asciiBytes "BAIF-TIMESTAMP/commitment/v1\x00" = some domain := by
  decide +kernel

theorem domain_length : domain.length = 29 := by decide

end Checker
