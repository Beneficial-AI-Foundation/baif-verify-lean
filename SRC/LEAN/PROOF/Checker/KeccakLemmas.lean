module

public import CODE.Checker.Keccak

public section

namespace Checker.Keccak

/-- The digest has 32 bytes, whatever the message: four lanes of eight bytes each. -/
theorem keccak256_length (m : List UInt8) : (keccak256 m).length = 32 := by
  simp [keccak256, laneBytes]

/-- A list of at least eight bytes starts with eight bytes. -/
theorem eight_of_length : ∀ {m : List UInt8}, 8 ≤ m.length →
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 rest, m = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, _ => ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h
  | [_, _, _, _, _, _], h | [_, _, _, _, _, _, _], h => by simp at h

/-- With at least `8 * n` bytes, `takeLanes n` gives `n` lanes and exactly the bytes after them. -/
theorem takeLanes_some : ∀ (n : Nat) (m : List UInt8), 8 * n ≤ m.length →
    ∃ ls, takeLanes n m = some (ls, m.drop (8 * n)) ∧ ls.length = n := by
  intro n
  induction n with
  | zero => intro m _; exact ⟨[], by simp [takeLanes]⟩
  | succ n ih =>
    intro m h
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, rfl⟩ := eight_of_length (m := m) (by omega)
    have h' : 8 * n ≤ rest.length := by simp at h; omega
    obtain ⟨ls, hls, hlen⟩ := ih rest h'
    refine ⟨lane b0 b1 b2 b3 b4 b5 b6 b7 :: ls, ?_, by simp [hlen]⟩
    simp [takeLanes, hls, Nat.mul_succ]

/-- `zeros n` has `n` bytes. -/
theorem zeros_length (n : Nat) : (zeros n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeros, ih]

/-- The padding fills the block: after a last part of `r` bytes it has `136 - r` bytes. -/
theorem pad_length (r : Nat) (h : r < 136) : (pad r).length = 136 - r := by
  unfold pad
  split
  · subst_vars; rfl
  · simp [zeros_length]; omega

/-- With fuel for no more than the whole blocks of `m`, `absorb` returns the bytes of `m` after
those blocks, unchanged: the fuel does not run out early and no byte is skipped. -/
theorem absorb_rest : ∀ (fuel : Nat) (m : List UInt8) (s : State), fuel ≤ m.length / 136 →
    (absorb fuel m s).2 = m.drop (136 * fuel) := by
  intro fuel
  induction fuel with
  | zero => intro m s _; simp [absorb]
  | succ fuel ih =>
    intro m s h
    have hm : 8 * 17 ≤ m.length := by omega
    obtain ⟨ls, hls, _⟩ := takeLanes_some 17 m hm
    have h' : fuel ≤ (m.drop 136).length / 136 := by simp; omega
    simp only [absorb, hls]
    rw [ih _ _ h', List.drop_drop]
    congr 1
    omega

/-- What `keccak256` pads is shorter than a block: the first `absorb` leaves `m.length % 136`
bytes. -/
theorem absorb_rest_length (m : List UInt8) (s : State) :
    (absorb (m.length / 136) m s).2.length = m.length % 136 := by
  rw [absorb_rest _ _ _ (Nat.le_refl _)]
  simp; omega

/-- A last part shorter than a block, with its padding, is exactly one block: the second
`absorb` of `keccak256` takes all of it. -/
theorem absorb_padded (last : List UInt8) (s : State) (h : last.length < 136) :
    (absorb 1 (last ++ pad last.length) s).2 = [] := by
  have hl : (last ++ pad last.length).length = 136 := by simp [pad_length _ h]; omega
  rw [absorb_rest 1 _ _ (by omega)]
  simp [hl]

/-- With fewer than `8 * n` bytes, `takeLanes n` gives `none`. -/
theorem takeLanes_none : ∀ (n : Nat) (m : List UInt8), m.length < 8 * n → takeLanes n m = none := by
  intro n
  induction n with
  | zero => intro m h; omega
  | succ n ih =>
    intro m h
    by_cases h8 : 8 ≤ m.length
    · obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, rfl⟩ := eight_of_length h8
      have h' : rest.length < 8 * n := by simp at h; omega
      simp [takeLanes, ih rest h']
    · match m, h8 with
      | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ | [_, _, _, _, _], _
      | [_, _, _, _, _, _], _ | [_, _, _, _, _, _, _], _ => rfl
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h8 => simp at h8

/-- When `takeLanes n` gives lanes, it gives exactly `n` of them, the input had at least `8 * n`
bytes, and what it returns with them is the input after its first `8 * n` bytes. -/
theorem takeLanes_eq_some {n : Nat} {m : List UInt8} {ls : List UInt64} {r : List UInt8}
    (h : takeLanes n m = some (ls, r)) : ls.length = n ∧ 8 * n ≤ m.length ∧ r = m.drop (8 * n) := by
  by_cases hn : 8 * n ≤ m.length
  · obtain ⟨ls', h', hlen⟩ := takeLanes_some n m hn
    rw [h'] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨hlen, hn, rfl⟩
  · rw [takeLanes_none n m (by omega)] at h
    exact absurd h (by simp)

/-- A list of 17 elements, named. -/
theorem eq_of_length_eq_seventeen {α : Type} : ∀ {ls : List α}, ls.length = 17 →
    ∃ l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16,
      ls = [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16]
  | [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16], _ =>
    ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, rfl⟩
  | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h
  | [_, _, _, _, _, _], h | [_, _, _, _, _, _, _], h | [_, _, _, _, _, _, _, _], h
  | [_, _, _, _, _, _, _, _, _], h | [_, _, _, _, _, _, _, _, _, _], h
  | [_, _, _, _, _, _, _, _, _, _, _], h | [_, _, _, _, _, _, _, _, _, _, _, _], h
  | [_, _, _, _, _, _, _, _, _, _, _, _, _], h | [_, _, _, _, _, _, _, _, _, _, _, _, _, _], h
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], h | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], h
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h => by
    simp at h

/-- One step of `absorb` with fewer than 136 bytes left: it stops, and returns the state and the
bytes as they are. -/
theorem absorb_succ_of_lt (fuel : Nat) (m : List UInt8) (s : State) (h : m.length < 136) :
    absorb (fuel + 1) m s = (s, m) := by
  simp [absorb, takeLanes_none 17 m (by omega)]

/-- One step of `absorb` with at least 136 bytes left: the first 136 bytes are read as exactly
17 lanes, which are added to the first 17 lanes of the state in the order of the reference (the
17-lane branch of `addBlock`, written out); then the permutation, and the next step on the
bytes after the first 136. -/
theorem absorb_succ_of_le (fuel : Nat) (m : List UInt8) (s : State) (h : 136 ≤ m.length) :
    ∃ l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16,
      takeLanes 17 m =
          some ([l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16], m.drop 136) ∧
        absorb (fuel + 1) m s =
          absorb fuel (m.drop 136) (permute roundConstants
            ⟨s.a00 ^^^ l0, s.a10 ^^^ l1, s.a20 ^^^ l2, s.a30 ^^^ l3, s.a40 ^^^ l4, s.a01 ^^^ l5,
             s.a11 ^^^ l6, s.a21 ^^^ l7, s.a31 ^^^ l8, s.a41 ^^^ l9, s.a02 ^^^ l10, s.a12 ^^^ l11,
             s.a22 ^^^ l12, s.a32 ^^^ l13, s.a42 ^^^ l14, s.a03 ^^^ l15, s.a13 ^^^ l16, s.a23, s.a33,
             s.a43, s.a04, s.a14, s.a24, s.a34, s.a44⟩) := by
  obtain ⟨ls, hls, hlen⟩ := takeLanes_some 17 m (by omega)
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, rfl⟩ :=
    eq_of_length_eq_seventeen hlen
  exact ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, hls,
    by simp only [absorb, hls]; rfl⟩

/-- Every step of `absorb`, for every fuel, input and state, is one of two. With fewer than 136
bytes left it stops and returns the state and the bytes as they are. With 136 or more,
`takeLanes 17` reads exactly 17 lanes from them and returns the bytes after the first 136; the
step adds those 17 lanes to the first 17 lanes of the state, in the order of the reference (the
17-lane branch of `addBlock`, written out here), applies the permutation, and goes on with the
bytes after the first 136. Outside the statement: `absorb` calls `addBlock` only in that step,
and `keccak256` reaches `addBlock` only through `absorb`, so `addBlock`'s other branch (any
number of lanes but 17) is never reached from either. -/
theorem absorb_succ (fuel : Nat) (m : List UInt8) (s : State) :
    (m.length < 136 ∧ absorb (fuel + 1) m s = (s, m)) ∨
    (136 ≤ m.length ∧ ∃ l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16,
      takeLanes 17 m =
          some ([l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16], m.drop 136) ∧
        absorb (fuel + 1) m s =
          absorb fuel (m.drop 136) (permute roundConstants
            ⟨s.a00 ^^^ l0, s.a10 ^^^ l1, s.a20 ^^^ l2, s.a30 ^^^ l3, s.a40 ^^^ l4, s.a01 ^^^ l5,
             s.a11 ^^^ l6, s.a21 ^^^ l7, s.a31 ^^^ l8, s.a41 ^^^ l9, s.a02 ^^^ l10, s.a12 ^^^ l11,
             s.a22 ^^^ l12, s.a32 ^^^ l13, s.a42 ^^^ l14, s.a03 ^^^ l15, s.a13 ^^^ l16, s.a23, s.a33,
             s.a43, s.a04, s.a14, s.a24, s.a34, s.a44⟩)) := by
  by_cases h : 136 ≤ m.length
  · exact Or.inr ⟨h, absorb_succ_of_le fuel m s h⟩
  · exact Or.inl ⟨by omega, absorb_succ_of_lt fuel m s (by omega)⟩

end Checker.Keccak
