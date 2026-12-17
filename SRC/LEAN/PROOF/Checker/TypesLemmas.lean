module

public import CODE.Checker.Types

public section

namespace Checker

/-! ## `ofName`, for any list of values and any naming -/

/-- What `ofName` finds is in the list and has exactly the name that was asked for. -/
theorem ofName_eq_some {α : Type} {name : α → List UInt8} {l : List α} {b : List UInt8} {x : α}
    (h : ofName name l b = some x) : name x = b ∧ x ∈ l := by
  induction l with
  | nil => simp [ofName] at h
  | cons y ys ih =>
    simp only [ofName] at h
    split at h
    · next hy =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨hy, List.mem_cons_self⟩
    · exact ⟨(ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

/-- `ofName` finds a value of the list by its own name, if no other value of the list has
that name. -/
theorem ofName_name {α : Type} {name : α → List UInt8} {l : List α} {x : α}
    (hx : x ∈ l) (hinj : ∀ y, y ∈ l → name y = name x → y = x) :
    ofName name l (name x) = some x := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [ofName]
    split
    · next hy => rw [hinj y List.mem_cons_self hy]
    · next hy =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact absurd rfl hy
      · exact ih hmem (fun z hz => hinj z (List.mem_cons_of_mem _ hz))

/-- `ofName` finds nothing exactly when no value of the list has that name. -/
theorem ofName_eq_none_iff {α : Type} {name : α → List UInt8} {l : List α} {b : List UInt8} :
    ofName name l b = none ↔ ∀ x, x ∈ l → name x ≠ b := by
  induction l with
  | nil => simp [ofName]
  | cons y ys ih =>
    simp only [ofName]
    split
    · next hy => simp only [reduceCtorEq, false_iff]; exact fun h => h y List.mem_cons_self hy
    · next hy =>
      rw [ih]
      constructor
      · intro h x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hy
        · exact h x hmem
      · exact fun h x hx => h x (List.mem_cons_of_mem _ hx)

/-! ## The six enumerations of protocol.py -/

namespace EvidenceReason

theorem mem_all (x : EvidenceReason) : x ∈ all := by
  cases x <;> simp [all]

theorem name_injective {x y : EvidenceReason} (h : name x = name y) : x = y := by
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

theorem parse_name (x : EvidenceReason) : parse (name x) = some x :=
  ofName_name (mem_all x) (fun _ _ h => name_injective h)

theorem name_of_parse {b : List UInt8} {x : EvidenceReason} (h : parse b = some x) : name x = b :=
  (ofName_eq_some h).1

end EvidenceReason

namespace PackageKind

theorem mem_all (x : PackageKind) : x ∈ all := by
  cases x <;> simp [all]

theorem name_injective {x y : PackageKind} (h : name x = name y) : x = y := by
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

theorem parse_name (x : PackageKind) : parse (name x) = some x :=
  ofName_name (mem_all x) (fun _ _ h => name_injective h)

theorem name_of_parse {b : List UInt8} {x : PackageKind} (h : parse b = some x) : name x = b :=
  (ofName_eq_some h).1

end PackageKind

namespace InputKind

theorem mem_all (x : InputKind) : x ∈ all := by
  cases x <;> simp [all]

theorem name_injective {x y : InputKind} (h : name x = name y) : x = y := by
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

theorem parse_name (x : InputKind) : parse (name x) = some x :=
  ofName_name (mem_all x) (fun _ _ h => name_injective h)

theorem name_of_parse {b : List UInt8} {x : InputKind} (h : parse b = some x) : name x = b :=
  (ofName_eq_some h).1

end InputKind

namespace ChainStatus

theorem mem_all (x : ChainStatus) : x ∈ all := by
  cases x <;> simp [all]

theorem name_injective {x y : ChainStatus} (h : name x = name y) : x = y := by
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

theorem parse_name (x : ChainStatus) : parse (name x) = some x :=
  ofName_name (mem_all x) (fun _ _ h => name_injective h)

theorem name_of_parse {b : List UInt8} {x : ChainStatus} (h : parse b = some x) : name x = b :=
  (ofName_eq_some h).1

end ChainStatus

namespace Finality

theorem mem_all (x : Finality) : x ∈ all := by
  cases x <;> simp [all]

theorem name_injective {x y : Finality} (h : name x = name y) : x = y := by
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

theorem parse_name (x : Finality) : parse (name x) = some x :=
  ofName_name (mem_all x) (fun _ _ h => name_injective h)

theorem name_of_parse {b : List UInt8} {x : Finality} (h : parse b = some x) : name x = b :=
  (ofName_eq_some h).1

end Finality

namespace Outcome

theorem mem_all (x : Outcome) : x ∈ all := by
  cases x <;> simp [all]

theorem name_injective {x y : Outcome} (h : name x = name y) : x = y := by
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

theorem parse_name (x : Outcome) : parse (name x) = some x :=
  ofName_name (mem_all x) (fun _ _ h => name_injective h)

theorem name_of_parse {b : List UInt8} {x : Outcome} (h : parse b = some x) : name x = b :=
  (ofName_eq_some h).1

end Outcome

namespace TxReason

theorem mem_all (x : TxReason) : x ∈ all := by
  cases x <;> simp [all]

theorem name_injective {x y : TxReason} (h : name x = name y) : x = y := by
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

theorem parse_name (x : TxReason) : parse (name x) = some x :=
  ofName_name (mem_all x) (fun _ _ h => name_injective h)

theorem name_of_parse {b : List UInt8} {x : TxReason} (h : parse b = some x) : name x = b :=
  (ofName_eq_some h).1

end TxReason

/-! ## Each name is the ASCII of the Python string

`asciiBytes` reads a string one character at a time. The kernel evaluates it on each literal
below, so the byte lists of Checker/Types.lean are compared with the strings and not with a
second list of numbers. -/

/-- One byte for each character, its code, if every character is ASCII (a code below 128).
For any other string there is no answer. -/
@[expose] def asciiBytes (s : String) : Option (List UInt8) :=
  if s.toList.all (fun c => c.toNat < 128) then some (s.toList.map (fun c => UInt8.ofNat c.toNat))
  else none

namespace EvidenceReason

theorem name_encoding : asciiBytes "encoding" = some (name .encoding) := by decide +kernel
theorem name_payload : asciiBytes "payload" = some (name .payload) := by decide +kernel

end EvidenceReason

namespace PackageKind

theorem name_evidence : asciiBytes "evidence" = some (name .evidence) := by decide +kernel
theorem name_evidenceBeforeFinality :
    asciiBytes "evidence_before_finality" = some (name .evidenceBeforeFinality) := by decide +kernel
theorem name_pendingRecordBackup :
    asciiBytes "pending_record_backup" = some (name .pendingRecordBackup) := by decide +kernel

end PackageKind

namespace InputKind

theorem name_pdf : asciiBytes "pdf" = some (name .pdf) := by decide +kernel
theorem name_digest : asciiBytes "digest" = some (name .digest) := by decide +kernel

end InputKind

namespace ChainStatus

theorem name_valid : asciiBytes "valid" = some (name .valid) := by decide +kernel
theorem name_invalid : asciiBytes "invalid" = some (name .invalid) := by decide +kernel
theorem name_pending : asciiBytes "pending" = some (name .pending) := by decide +kernel
theorem name_unavailable : asciiBytes "unavailable" = some (name .unavailable) := by decide +kernel
theorem name_notChecked : asciiBytes "not_checked" = some (name .notChecked) := by decide +kernel

end ChainStatus

namespace Finality

theorem name_noInclusion : asciiBytes "none" = some (name .noInclusion) := by decide +kernel
theorem name_included : asciiBytes "included" = some (name .included) := by decide +kernel
theorem name_finalized : asciiBytes "finalized" = some (name .finalized) := by decide +kernel

end Finality

namespace Outcome

theorem name_pdfConfirmed : asciiBytes "pdf_confirmed" = some (name .pdfConfirmed) := by decide +kernel
theorem name_digestConfirmed : asciiBytes "digest_confirmed" = some (name .digestConfirmed) := by decide +kernel
theorem name_confirmedNoFile : asciiBytes "confirmed_no_file" = some (name .confirmedNoFile) := by decide +kernel
theorem name_matchPending : asciiBytes "match_pending" = some (name .matchPending) := by decide +kernel
theorem name_pending : asciiBytes "pending" = some (name .pending) := by decide +kernel
theorem name_processing : asciiBytes "processing" = some (name .processing) := by decide +kernel
theorem name_completing : asciiBytes "completing" = some (name .completing) := by decide +kernel
theorem name_mismatch : asciiBytes "mismatch" = some (name .mismatch) := by decide +kernel
theorem name_invalid : asciiBytes "invalid" = some (name .invalid) := by decide +kernel
theorem name_unavailable : asciiBytes "unavailable" = some (name .unavailable) := by decide +kernel

end Outcome

end Checker
