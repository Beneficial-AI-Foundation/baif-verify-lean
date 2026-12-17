module

public import CODE.Checker.Secp256k1

public section

namespace Checker.Secp256k1

theorem range_of_recover {r s v z : Nat} {q : Nat × Nat} (h : recover r s v z = some q) :
    0 < r ∧ r < n ∧ 0 < s ∧ s < n ∧ v < 2 := by
  unfold recover at h
  split at h
  · assumption
  · cases h

theorem address_eq_drop (qx qy : Nat) :
    address qx qy = (Keccak.keccak256 (bytesOfNat 32 qx ++ bytesOfNat 32 qy)).drop 12 := by
  unfold address
  generalize Keccak.keccak256 (bytesOfNat 32 qx ++ bytesOfNat 32 qy) = l
  match l with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _] => rfl

/-- `Keccak.keccak256` gives 32 bytes, whatever the message: four lanes of eight bytes each.
Private, so that this file can be joined with a lemma file of Keccak.lean that states the same
fact under its own name. -/
private theorem keccak256_length_32 (m : List UInt8) : (Keccak.keccak256 m).length = 32 := by
  simp [Keccak.keccak256, Keccak.laneBytes]

theorem address_length (qx qy : Nat) : (address qx qy).length = 20 := by
  rw [address_eq_drop, List.length_drop, keccak256_length_32]

end Checker.Secp256k1
