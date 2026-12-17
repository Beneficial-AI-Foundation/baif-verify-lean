module

public import PROOF.Checker.TransactionLemmas
public import PROOF.Checker.RlpLemmas

public section

namespace Checker.Rlp

/-! ## Lengths: an encoding below 2^64 bytes has every length below 2^64 -/

theorem encodeBytes_length_ge (s : List UInt8) : s.length ≤ (encodeBytes s).length := by
  match s with
  | [] => simp
  | [x] => simp only [encodeBytes]; split <;> simp
  | x :: y :: zs => simp [encodeBytes]

theorem encode_list_length_ge (items : List Item) :
    ((items.map encode).flatten).length ≤ (encode (.list items)).length := by
  rw [encode_list]; simp

/-- The encoding of each item of a list is no longer than the encodings of all of them. -/
theorem encode_length_le_flatten {items : List Item} {i : Item} (hi : i ∈ items) :
    (encode i).length ≤ ((items.map encode).flatten).length := by
  induction items with
  | nil => simp at hi
  | cons j js ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp hi with rfl | hi
    · omega
    · have := ih hi; omega

/-- The encodings of the items of a list are shorter than the encoding of the list: its header
comes first. -/
theorem flatten_length_lt_encode_list (items : List Item) :
    ((items.map encode).flatten).length < (encode (.list items)).length := by
  rw [encode_list, List.length_append]
  have := lengthPrefix_ne_nil 192 ((items.map encode).flatten).length
  cases hp : lengthPrefix 192 ((items.map encode).flatten).length with
  | nil => exact absurd hp this
  | cons _ _ => simp

/-- `lengthsFit_of_encode_length` for encodings of at most `n` bytes. -/
theorem lengthsFit_of_encode_length_le (n : Nat) :
    ∀ t : Item, (encode t).length ≤ n → (encode t).length < 2 ^ 64 → t.LengthsFit := by
  induction n with
  | zero =>
    intro t hn _
    have := encode_length_pos t
    omega
  | succ n ih =>
    intro t hn h
    cases t with
    | bytes s =>
      rw [lengthsFit_bytes]
      rw [encode_bytes] at h
      have := encodeBytes_length_ge s
      omega
    | list items =>
      rw [lengthsFit_list, listFits_iff]
      have hle := encode_list_length_ge items
      have hlt := flatten_length_lt_encode_list items
      refine ⟨by omega, fun i hi => ih i ?_ ?_⟩
      · have := encode_length_le_flatten (items := items) hi
        omega
      · have := encode_length_le_flatten (items := items) hi
        omega

/-- If the encoding of an item has fewer than 2^64 bytes, so has every length that it writes
into a header (`Item.LengthsFit`). -/
theorem lengthsFit_of_encode_length (t : Item) (h : (encode t).length < 2 ^ 64) :
    t.LengthsFit :=
  lengthsFit_of_encode_length_le _ t (Nat.le_refl _) h

end Checker.Rlp

namespace Checker.Transaction

/-! ## What the statements say: well-shaped fields -/

/-- The fields that eth-account reads from the 12 items of a signed type-2 transaction without
refusing them, beyond what the layout of `itemOfTx` already says: `to` has 0 or 20 bytes, the
address of each entry of the access list has 20 bytes and each of its storage keys 32 bytes, and
neither `r` nor `s` is 0. -/
@[expose] def WellShaped (f : TxFields) : Prop :=
  (f.to.length = 0 ∨ f.to.length = 20) ∧
  (∀ e ∈ f.accessList, e.address.length = 20 ∧ ∀ k ∈ e.storageKeys, k.length = 32) ∧
  f.r ≠ 0 ∧ f.s ≠ 0

/-! ## The fields of `itemOfTx f`, read back -/

theorem keysOfItems_map_of_length (ks : List (List UInt8)) (acc : List (List UInt8))
    (h : ∀ k ∈ ks, k.length = 32) :
    keysOfItems (ks.map Rlp.Item.bytes) acc = some (acc.reverse ++ ks) := by
  induction ks generalizing acc with
  | nil => simp [keysOfItems]
  | cons k ks ih =>
    simp only [List.map_cons, keysOfItems]
    simp only [h k (by simp), ↓reduceIte]
    rw [ih (k :: acc) (fun k' hk' => h k' (by simp [hk']))]
    simp

theorem keysOfItems_map_length {ks : List (List UInt8)} {acc r : List (List UInt8)}
    (h : keysOfItems (ks.map Rlp.Item.bytes) acc = some r) : ∀ k ∈ ks, k.length = 32 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, keysOfItems] at h
    split at h
    · rename_i hk
      intro k' hk'
      rcases List.mem_cons.mp hk' with rfl | hk'
      · exact hk
      · exact ih h k' hk'
    · cases h

theorem entriesOfItems_map_of_length (es : List AccessEntry) (acc : List AccessEntry)
    (h : ∀ e ∈ es, e.address.length = 20 ∧ ∀ k ∈ e.storageKeys, k.length = 32) :
    entriesOfItems (es.map (fun e =>
      Rlp.Item.list [.bytes e.address, .list (e.storageKeys.map Rlp.Item.bytes)])) acc =
      some (acc.reverse ++ es) := by
  induction es generalizing acc with
  | nil => simp [entriesOfItems]
  | cons e es ih =>
    obtain ⟨ha, hk⟩ := h e (by simp)
    simp only [List.map_cons, entriesOfItems, ha, ↓reduceIte, keysOfItems_map_of_length _ _ hk,
      List.reverse_nil, List.nil_append]
    rw [ih _ (fun e' he' => h e' (by simp [he']))]
    simp

theorem entriesOfItems_map_length {es : List AccessEntry} {acc r : List AccessEntry}
    (h : entriesOfItems (es.map (fun e =>
      Rlp.Item.list [.bytes e.address, .list (e.storageKeys.map Rlp.Item.bytes)])) acc = some r) :
    ∀ e ∈ es, e.address.length = 20 ∧ ∀ k ∈ e.storageKeys, k.length = 32 := by
  induction es generalizing acc with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, entriesOfItems] at h
    split at h
    · rename_i ha
      split at h
      · rename_i keys hk
        intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact ⟨ha, keysOfItems_map_length hk⟩
        · exact ih h e' he'
      · cases h
    · cases h

theorem txOfItem_itemOfTx {f : TxFields} (hto : f.to.length = 0 ∨ f.to.length = 20)
    (hal : ∀ e ∈ f.accessList, e.address.length = 20 ∧ ∀ k ∈ e.storageKeys, k.length = 32) :
    txOfItem (itemOfTx f) = some f := by
  simp only [itemOfTx, txOfItem, natField, Rlp.natOf_natBytes, toField, hto, ↓reduceIte, dataField,
    accessListField, accessListItem_eq, entriesOfItems_map_of_length _ _ hal, List.reverse_nil,
    List.nil_append]

theorem txOfItem_itemOfTx_shape {f f' : TxFields} (h : txOfItem (itemOfTx f) = some f') :
    (f.to.length = 0 ∨ f.to.length = 20) ∧
    ∀ e ∈ f.accessList, e.address.length = 20 ∧ ∀ k ∈ e.storageKeys, k.length = 32 := by
  by_cases hto : f.to.length = 0 ∨ f.to.length = 20
  · refine ⟨hto, ?_⟩
    cases hk : entriesOfItems (f.accessList.map (fun e =>
        Rlp.Item.list [.bytes e.address, .list (e.storageKeys.map Rlp.Item.bytes)])) [] with
    | none =>
      simp [itemOfTx, txOfItem, natField, Rlp.natOf_natBytes, toField, dataField,
        accessListField, accessListItem_eq, hk] at h
    | some r => exact entriesOfItems_map_length hk
  · simp only [itemOfTx, txOfItem, natField, Rlp.natOf_natBytes, toField, hto, ↓reduceIte] at h
    simp at h

theorem itemOfTx_depth (f : TxFields) : (itemOfTx f).depth ≤ 4 := by
  have hkeys (ks : List (List UInt8)) : Rlp.Item.depthList (ks.map Rlp.Item.bytes) = 0 := by
    induction ks with
    | nil => simp [Rlp.Item.depthList]
    | cons k ks ih => simp [Rlp.Item.depthList, Rlp.depth_bytes, ih]
  have hal : (accessListItem f.accessList).depth ≤ 3 := by
    rw [accessListItem_eq, Rlp.depth_list]
    have : Rlp.Item.depthList (f.accessList.map (fun e =>
        Rlp.Item.list [.bytes e.address, .list (e.storageKeys.map Rlp.Item.bytes)])) ≤ 2 := by
      rw [Rlp.depthList_le_iff]
      intro i hi
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hi
      simp [Rlp.depth_list, Rlp.depth_bytes, Rlp.Item.depthList, hkeys]
    omega
  simp only [itemOfTx, Rlp.depth_list, Rlp.Item.depthList, Rlp.depth_bytes]
  omega

/-! ## decodeTx, case by case -/

theorem shape_of_decode {rest : List UInt8} {item : Rlp.Item} {f : TxFields}
    (hd : Rlp.decode rest = some item) (ht : txOfItem item = some f) (hr : f.r ≠ 0)
    (hs : f.s ≠ 0) : WellShaped f ∧ rest = Rlp.encode (itemOfTx f) := by
  have hi := txOfItem_some ht
  subst hi
  have hsh := txOfItem_itemOfTx_shape ht
  exact ⟨⟨hsh.1, hsh.2, hr, hs⟩, (Rlp.encode_of_decode rest _ hd).symm⟩

theorem decode_itemOfTx {f : TxFields} (hfit : (Rlp.encode (itemOfTx f)).length < 2 ^ 64) :
    Rlp.decode (Rlp.encode (itemOfTx f)) = some (itemOfTx f) :=
  Rlp.decode_encode _ (by have := itemOfTx_depth f; simp only [Rlp.maxDepth]; omega)
    (Rlp.lengthsFit_of_encode_length _ hfit)

theorem decodeTx_size {raw : List UInt8} (h : raw.length < 2 ∨ 512 < raw.length) :
    decodeTx raw = .error .encoding := by
  unfold decodeTx
  simp only [h, ↓reduceIte]

theorem decodeTx_type {b0 : UInt8} {rest : List UInt8} (h2 : 2 ≤ (b0 :: rest).length)
    (h512 : (b0 :: rest).length ≤ 512) (hb : b0 ≠ 2) :
    decodeTx (b0 :: rest) = .error .type := by
  unfold decodeTx
  rw [ite_eq_right (by omega)]
  simp [hb]

theorem decodeTx_not_shape {rest : List UInt8}
    (hn : ¬ ∃ f, WellShaped f ∧ rest = Rlp.encode (itemOfTx f)) :
    decodeTx (2 :: rest) = .error .encoding := by
  unfold decodeTx
  split
  · rfl
  · simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    cases hd : Rlp.decode rest with
    | none => rfl
    | some item =>
      simp only
      cases ht : txOfItem item with
      | none => rfl
      | some f =>
        simp only
        by_cases hrs : f.r = 0 ∨ f.s = 0
        · simp only [hrs, ↓reduceIte]
        · exact absurd ⟨f, shape_of_decode hd ht (by omega) (by omega)⟩ hn

theorem decodeTx_shape {f : TxFields} (h512 : (2 :: Rlp.encode (itemOfTx f)).length ≤ 512)
    (hw : WellShaped f) :
    decodeTx (2 :: Rlp.encode (itemOfTx f)) =
      if ¬ f.v < 2 ∨ ¬ (0 < f.s ∧ f.s ≤ Secp256k1.n / 2) ∨ ¬ (0 < f.r ∧ f.r < Secp256k1.n) then
        .error .signature
      else
        match Secp256k1.recover f.r f.s f.v (signingHash f) with
        | none => .error .signature
        | some (qx, qy) => .ok (f, Secp256k1.address qx qy) := by
  have hpos := Rlp.encode_length_pos (itemOfTx f)
  have hdec := decode_itemOfTx (f := f) (by simp only [List.length_cons] at h512; omega)
  have htx := txOfItem_itemOfTx hw.1 hw.2.1
  have hrs : ¬ (f.r = 0 ∨ f.s = 0) := by have := hw.2.2; omega
  unfold decodeTx
  rw [ite_eq_right (by simp only [List.length_cons] at h512 ⊢; omega)]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, hdec, htx, hrs]
  rfl

/-- Every input is in one of four cases: a size outside 2 to 512 bytes; a first byte other than
2; the rest not the encoding of well-shaped fields; the encoding of well-shaped fields. -/
theorem decodeTx_cases (raw : List UInt8) :
    (raw.length < 2 ∨ 512 < raw.length) ∨
    (2 ≤ raw.length ∧ raw.length ≤ 512 ∧ ∃ b0 rest, raw = b0 :: rest ∧ b0 ≠ 2) ∨
    (raw.length ≤ 512 ∧ ∃ rest, raw = 2 :: rest ∧
      ¬ ∃ f, WellShaped f ∧ rest = Rlp.encode (itemOfTx f)) ∨
    (raw.length ≤ 512 ∧ ∃ f, WellShaped f ∧ raw = 2 :: Rlp.encode (itemOfTx f)) := by
  by_cases hs : raw.length < 2 ∨ 512 < raw.length
  · exact Or.inl hs
  · right
    match raw with
    | [] => simp at hs
    | b0 :: rest =>
      by_cases hb : b0 = 2
      · subst hb
        right
        by_cases hw : ∃ f, WellShaped f ∧ rest = Rlp.encode (itemOfTx f)
        · obtain ⟨f, hw, rfl⟩ := hw
          exact Or.inr ⟨by omega, f, hw, rfl⟩
        · exact Or.inl ⟨by omega, rest, rfl, hw⟩
      · exact Or.inl ⟨by omega, by omega, b0, rest, rfl, hb⟩

/-! ## Requirement R6.3: each answer of `decodeTx`, exactly when -/

/-- **R6.3.1** `decodeTx` refuses with `encoding` exactly when the input has fewer than 2 or more
than 512 bytes, or its first byte is 2 and the bytes after it are not the RLP encoding
(`Rlp.encode`) of `itemOfTx f` for any well-shaped `f` (`WellShaped`). -/
theorem decodeTx_encoding_iff (raw : List UInt8) :
    decodeTx raw = .error .encoding ↔
      raw.length < 2 ∨ 512 < raw.length ∨
      (raw.head? = some 2 ∧ ¬ ∃ f, WellShaped f ∧ raw.tail = Rlp.encode (itemOfTx f)) := by
  rcases decodeTx_cases raw with h | ⟨h2, h512, b0, rest, rfl, hb⟩ | ⟨h512, rest, rfl, hn⟩ |
      ⟨h512, f, hw, rfl⟩
  · simp only [decodeTx_size h, true_iff]
    omega
  · rw [decodeTx_type h2 h512 hb]
    simp only [Except.error.injEq, reduceCtorEq, false_iff, List.head?_cons, Option.some.injEq, hb,
      false_and, or_false]
    omega
  · rw [decodeTx_not_shape hn]
    simp only [List.head?_cons, List.tail_cons, true_and, hn, not_false_eq_true, or_true]
  · rw [decodeTx_shape h512 hw]
    constructor
    · intro h
      exfalso
      split at h
      · cases h
      · split at h <;> cases h
    · rintro (h | h | ⟨-, h⟩)
      · simp only [List.length_cons] at h; have := Rlp.encode_length_pos (itemOfTx f); omega
      · omega
      · exact absurd ⟨f, hw, rfl⟩ h

/-- **R6.3.2** `decodeTx` refuses with `type` exactly when the input has 2 to 512 bytes and its
first byte is not 2. -/
theorem decodeTx_type_iff (raw : List UInt8) :
    decodeTx raw = .error .type ↔
      2 ≤ raw.length ∧ raw.length ≤ 512 ∧ raw.head? ≠ some 2 := by
  rcases decodeTx_cases raw with h | ⟨h2, h512, b0, rest, rfl, hb⟩ | ⟨h512, rest, rfl, hn⟩ |
      ⟨h512, f, hw, rfl⟩
  · rw [decodeTx_size h]
    simp only [Except.error.injEq, reduceCtorEq, false_iff]
    omega
  · rw [decodeTx_type h2 h512 hb]
    simp only [List.head?_cons, ne_eq, Option.some.injEq, hb, not_false_eq_true, and_true, true_iff]
    exact ⟨h2, h512⟩
  · rw [decodeTx_not_shape hn]
    simp only [Except.error.injEq, reduceCtorEq, List.head?_cons, ne_eq, not_true_eq_false,
      and_false]
  · rw [decodeTx_shape h512 hw]
    simp only [List.head?_cons, ne_eq, not_true_eq_false, and_false, iff_false]
    intro h
    split at h
    · cases h
    · split at h <;> cases h

/-- **R6.3.3** `decodeTx` refuses with `signature` exactly when the input has at most 512 bytes and
is the byte 2 followed by the RLP encoding of `itemOfTx f` for a well-shaped `f` such that
`2 ≤ v`, or `n / 2 < s`, or `n ≤ r`, or `Secp256k1.recover` gives no point for `r`, `s`, `v` and
`signingHash f`. -/
theorem decodeTx_signature_iff (raw : List UInt8) :
    decodeTx raw = .error .signature ↔
      raw.length ≤ 512 ∧ ∃ f, WellShaped f ∧ raw = 2 :: Rlp.encode (itemOfTx f) ∧
        (2 ≤ f.v ∨ Secp256k1.n / 2 < f.s ∨ Secp256k1.n ≤ f.r ∨
          Secp256k1.recover f.r f.s f.v (signingHash f) = none) := by
  rcases decodeTx_cases raw with h | ⟨h2, h512, b0, rest, rfl, hb⟩ | ⟨h512, rest, rfl, hn⟩ |
      ⟨h512, f, hw, rfl⟩
  · rw [decodeTx_size h]
    simp only [Except.error.injEq, reduceCtorEq, false_iff, not_and, not_exists]
    intro h512 f _ hraw _
    have := Rlp.encode_length_pos (itemOfTx f)
    subst hraw
    simp only [List.length_cons] at h h512
    omega
  · rw [decodeTx_type h2 h512 hb]
    simp only [Except.error.injEq, reduceCtorEq, false_iff, not_and, not_exists]
    intro _ f _ hraw _
    exact hb (List.cons.inj hraw).1
  · rw [decodeTx_not_shape hn]
    simp only [Except.error.injEq, reduceCtorEq, false_iff, not_and, not_exists]
    intro _ f hw hraw _
    exact hn ⟨f, hw, (List.cons.inj hraw).2⟩
  · rw [decodeTx_shape h512 hw]
    have hr0 := hw.2.2.1
    have hs0 := hw.2.2.2
    constructor
    · intro h
      refine ⟨h512, f, hw, rfl, ?_⟩
      split at h
      · rename_i hbad
        omega
      · rename_i hgood
        split at h
        · rename_i hrec
          exact Or.inr (Or.inr (Or.inr hrec))
        · cases h
    · rintro ⟨-, f', hw', hraw, hbad⟩
      have hf : f' = f := by
        have h1 := (List.cons.inj hraw).2
        have h2 : Rlp.decode (Rlp.encode (itemOfTx f)) = Rlp.decode (Rlp.encode (itemOfTx f')) :=
          by rw [h1]
        rw [decode_itemOfTx (by simp only [List.length_cons] at h512; omega),
          decode_itemOfTx (by rw [← h1]; simp only [List.length_cons] at h512; omega)] at h2
        have h3 := congrArg txOfItem (Option.some.inj h2)
        rw [txOfItem_itemOfTx hw.1 hw.2.1, txOfItem_itemOfTx hw'.1 hw'.2.1] at h3
        exact (Option.some.inj h3).symm
      subst hf
      split
      · rfl
      · rename_i hgood
        split
        · rfl
        · rename_i qx qy hrec
          exfalso
          rcases hbad with hbad | hbad | hbad | hbad
          · omega
          · omega
          · omega
          · rw [hrec] at hbad; cases hbad

/-- **R6.3.4** `decodeTx` accepts the input with the fields `f` and the address `a` exactly when
the input has at most 512 bytes and is the byte 2 followed by the RLP encoding of `itemOfTx f`,
`f` is well-shaped, `v < 2`, `s ≤ n / 2`, `r < n`, and `Secp256k1.recover` gives a point
`(qx, qy)` for `r`, `s`, `v` and `signingHash f` with `Secp256k1.address qx qy = a`. -/
theorem decodeTx_ok_iff (raw : List UInt8) (f : TxFields) (a : List UInt8) :
    decodeTx raw = .ok (f, a) ↔
      raw.length ≤ 512 ∧ WellShaped f ∧ raw = 2 :: Rlp.encode (itemOfTx f) ∧
      f.v < 2 ∧ f.s ≤ Secp256k1.n / 2 ∧ f.r < Secp256k1.n ∧
      ∃ qx qy, Secp256k1.recover f.r f.s f.v (signingHash f) = some (qx, qy) ∧
        Secp256k1.address qx qy = a := by
  constructor
  · intro h
    obtain ⟨hlo, hhi, rest, item, hraw, hdec, htx, hv, hr0, hrn, hs0, hsn, hrec⟩ := decodeTx_ok h
    obtain ⟨hw, he⟩ := shape_of_decode hdec htx (by omega) (by omega)
    exact ⟨hhi, hw, he ▸ hraw, hv, hsn, hrn, hrec⟩
  · rintro ⟨h512, hw, rfl, hv, hsn, hrn, qx, qy, hrec, rfl⟩
    rw [decodeTx_shape h512 hw]
    have hr0 := hw.2.2.1
    have hs0 := hw.2.2.2
    rw [ite_eq_right (by omega)]
    simp only [hrec]

/-! ## check -/

/-! ## check, case by case -/

/-- `decodeTx` refuses only with `encoding`, `type` or `signature`. -/
theorem decodeTx_error_cases {raw : List UInt8} {r : TxReason} (h : decodeTx raw = .error r) :
    r = .encoding ∨ r = .type ∨ r = .signature := by
  rcases decodeTx_cases raw with hs | ⟨h2, h512, b0, rest, rfl, hb⟩ | ⟨h512, rest, rfl, hn⟩ |
      ⟨h512, f, hw, rfl⟩
  · rw [decodeTx_size hs] at h; cases h; simp
  · rw [decodeTx_type h2 h512 hb] at h; cases h; simp
  · rw [decodeTx_not_shape hn] at h; cases h; simp
  · rw [decodeTx_shape h512 hw] at h
    split at h
    · cases h; simp
    · split at h
      · cases h; simp
      · cases h

theorem decodeTx_ok_to {raw : List UInt8} {f : TxFields} {a : List UInt8}
    (h : decodeTx raw = .ok (f, a)) : f.to.length = 0 ∨ f.to.length = 20 :=
  ((decodeTx_ok_iff raw f a).mp h).2.1.1

theorem bytesEq_eq_false_iff (a b : List UInt8) : bytesEq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, bytesEq_iff]

theorem differsFromExpected_iff (d : List UInt8) (e : Option (List UInt8)) :
    differsFromExpected d e = true ↔ ∃ x, e = some x ∧ d ≠ x := by
  cases e with
  | none => simp [differsFromExpected]
  | some x => simp [differsFromExpected, bytesEq_eq_false_iff]

/-- `check` on an input that `decodeTx` refuses: the same reason. -/
theorem check_of_decodeTx_error {raw : List UInt8} {c : Nat} {snd : List UInt8}
    {e : Option (List UInt8)} {r : TxReason} (h : decodeTx raw = .error r) :
    check raw c snd e = .error (.reason r) := by
  unfold check
  rw [h]

/-- `check` on an input that `decodeTx` accepts, with every test written with `=` and `≠`. -/
theorem check_of_decodeTx_ok {raw : List UInt8} {c : Nat} {snd : List UInt8}
    {e : Option (List UInt8)} {f : TxFields} {a : List UInt8} (h : decodeTx raw = .ok (f, a)) :
    check raw c snd e =
      if f.chainId ≠ c then .error (.reason .chain)
      else if f.to = [] then .error (.reason .recipient)
      else if a ≠ snd then .error (.reason .sender)
      else if f.to ≠ a then .error (.reason .recipient)
      else if f.value ≠ 0 then .error (.reason .value)
      else if f.accessList ≠ [] then .error (.reason .accessList)
      else
        match parsePayload f.data with
        | .error _ => .error (.reason .payload)
        | .ok _ =>
          if differsFromExpected f.data e then .error (.reason .commitment)
          else if f.gas < calldataGas f.data then .error (.reason .gas)
          else if f.maxFeePerGas < f.maxPriorityFeePerGas then .error (.reason .fees)
          else if f.chainId = 0 then .error .noReason
          else
            .ok { raw := raw, hash := Keccak.keccak256 raw,
                  intent := { chainId := f.chainId, sender := a, nonce := f.nonce,
                              gasLimit := f.gas, maxFeePerGas := f.maxFeePerGas,
                              maxPriorityFeePerGas := f.maxPriorityFeePerGas,
                              data := f.data } } := by
  have hto := decodeTx_ok_to h
  have hto' : (f.to.length = 0 ∨ f.to.length ≠ 20) ↔ f.to = [] := by
    rw [← List.length_eq_zero_iff]; omega
  have hsnd : (!bytesEq a snd) = true ↔ a ≠ snd := by simp [bytesEq_eq_false_iff]
  have hrec : (!bytesEq f.to a) = true ↔ f.to ≠ a := by simp [bytesEq_eq_false_iff]
  have hal : f.accessList.length ≠ 0 ↔ f.accessList ≠ [] := by
    simp [List.length_eq_zero_iff]
  unfold check
  rw [h]
  simp only [hto', hsnd, hrec, hal]
  rfl

theorem differsFromExpected_false {d : List UInt8} {e : Option (List UInt8)}
    (h : ∀ x, e = some x → d = x) : ¬ differsFromExpected d e = true := by
  intro hd
  obtain ⟨x, hx, hne⟩ := (differsFromExpected_iff d e).mp hd
  exact hne (h x hx)

section leaves

variable {raw : List UInt8} {c : Nat} {snd : List UInt8} {e : Option (List UInt8)}
  {f : TxFields} {a : List UInt8}

/-! What `check` returns on an input that `decodeTx` accepts, at each test in turn. -/

theorem check_at_chain (hd : decodeTx raw = .ok (f, a)) (h1 : f.chainId ≠ c) :
    check raw c snd e = .error (.reason .chain) := by
  rw [check_of_decodeTx_ok hd, ite_eq_left h1]

theorem check_at_recipient_empty (hd : decodeTx raw = .ok (f, a)) (h1 : f.chainId = c)
    (h2 : f.to = []) : check raw c snd e = .error (.reason .recipient) := by
  rw [check_of_decodeTx_ok hd, ite_eq_right (fun h => h h1), ite_eq_left h2]

theorem check_at_sender (hd : decodeTx raw = .ok (f, a)) (h1 : f.chainId = c) (h2 : f.to ≠ [])
    (h3 : a ≠ snd) : check raw c snd e = .error (.reason .sender) := by
  rw [check_of_decodeTx_ok hd, ite_eq_right (fun h => h h1), ite_eq_right h2, ite_eq_left h3]

theorem check_at_recipient_signer (hd : decodeTx raw = .ok (f, a)) (h1 : f.chainId = c)
    (h2 : f.to ≠ []) (h3 : a = snd) (h4 : f.to ≠ a) :
    check raw c snd e = .error (.reason .recipient) := by
  rw [check_of_decodeTx_ok hd, ite_eq_right (fun h => h h1), ite_eq_right h2,
    ite_eq_right (fun h => h h3), ite_eq_left h4]

theorem check_at_value (hd : decodeTx raw = .ok (f, a)) (h1 : f.chainId = c) (h2 : f.to ≠ [])
    (h3 : a = snd) (h4 : f.to = a) (h5 : f.value ≠ 0) :
    check raw c snd e = .error (.reason .value) := by
  rw [check_of_decodeTx_ok hd, ite_eq_right (fun h => h h1), ite_eq_right h2,
    ite_eq_right (fun h => h h3), ite_eq_right (fun h => h h4), ite_eq_left h5]

theorem check_at_accessList (hd : decodeTx raw = .ok (f, a)) (h1 : f.chainId = c)
    (h2 : f.to ≠ []) (h3 : a = snd) (h4 : f.to = a) (h5 : f.value = 0) (h6 : f.accessList ≠ []) :
    check raw c snd e = .error (.reason .accessList) := by
  rw [check_of_decodeTx_ok hd, ite_eq_right (fun h => h h1), ite_eq_right h2,
    ite_eq_right (fun h => h h3), ite_eq_right (fun h => h h4), ite_eq_right (fun h => h h5),
    ite_eq_left h6]

theorem check_at_payload (hd : decodeTx raw = .ok (f, a)) (h1 : f.chainId = c)
    (h2 : f.to ≠ []) (h3 : a = snd) (h4 : f.to = a) (h5 : f.value = 0) (h6 : f.accessList = [])
    (h7 : ∃ r, parsePayload f.data = .error r) :
    check raw c snd e = .error (.reason .payload) := by
  obtain ⟨r, h7⟩ := h7
  rw [check_of_decodeTx_ok hd, ite_eq_right (fun h => h h1), ite_eq_right h2,
    ite_eq_right (fun h => h h3), ite_eq_right (fun h => h h4), ite_eq_right (fun h => h h5),
    ite_eq_right (fun h => h h6), h7]

/-- `check` once the tests up to the payload passed: the rest of the tests. -/
theorem check_after_payload {cm : List UInt8} (hd : decodeTx raw = .ok (f, a))
    (h1 : f.chainId = c) (h2 : f.to ≠ []) (h3 : a = snd) (h4 : f.to = a) (h5 : f.value = 0)
    (h6 : f.accessList = []) (h7 : parsePayload f.data = .ok cm) :
    check raw c snd e =
      if differsFromExpected f.data e then .error (.reason .commitment)
      else if f.gas < calldataGas f.data then .error (.reason .gas)
      else if f.maxFeePerGas < f.maxPriorityFeePerGas then .error (.reason .fees)
      else if f.chainId = 0 then .error .noReason
      else
        .ok { raw := raw, hash := Keccak.keccak256 raw,
              intent := { chainId := f.chainId, sender := a, nonce := f.nonce,
                          gasLimit := f.gas, maxFeePerGas := f.maxFeePerGas,
                          maxPriorityFeePerGas := f.maxPriorityFeePerGas, data := f.data } } := by
  rw [check_of_decodeTx_ok hd, ite_eq_right (fun h => h h1), ite_eq_right h2,
    ite_eq_right (fun h => h h3), ite_eq_right (fun h => h h4), ite_eq_right (fun h => h h5),
    ite_eq_right (fun h => h h6), h7]

theorem check_at_commitment (hd : decodeTx raw = .ok (f, a)) (h1 : f.chainId = c)
    (h2 : f.to ≠ []) (h3 : a = snd) (h4 : f.to = a) (h5 : f.value = 0) (h6 : f.accessList = [])
    (h7 : ∃ cm, parsePayload f.data = .ok cm) (h8 : ∃ x, e = some x ∧ f.data ≠ x) :
    check raw c snd e = .error (.reason .commitment) := by
  obtain ⟨cm, h7⟩ := h7
  rw [check_after_payload hd h1 h2 h3 h4 h5 h6 h7,
    ite_eq_left ((differsFromExpected_iff _ _).mpr h8)]

theorem check_at_gas (hd : decodeTx raw = .ok (f, a)) (h1 : f.chainId = c)
    (h2 : f.to ≠ []) (h3 : a = snd) (h4 : f.to = a) (h5 : f.value = 0) (h6 : f.accessList = [])
    (h7 : ∃ cm, parsePayload f.data = .ok cm) (h8 : ∀ x, e = some x → f.data = x)
    (h9 : f.gas < calldataGas f.data) :
    check raw c snd e = .error (.reason .gas) := by
  obtain ⟨cm, h7⟩ := h7
  rw [check_after_payload hd h1 h2 h3 h4 h5 h6 h7, ite_eq_right (differsFromExpected_false h8),
    ite_eq_left h9]

theorem check_at_fees (hd : decodeTx raw = .ok (f, a)) (h1 : f.chainId = c)
    (h2 : f.to ≠ []) (h3 : a = snd) (h4 : f.to = a) (h5 : f.value = 0) (h6 : f.accessList = [])
    (h7 : ∃ cm, parsePayload f.data = .ok cm) (h8 : ∀ x, e = some x → f.data = x)
    (h9 : calldataGas f.data ≤ f.gas) (h10 : f.maxFeePerGas < f.maxPriorityFeePerGas) :
    check raw c snd e = .error (.reason .fees) := by
  obtain ⟨cm, h7⟩ := h7
  rw [check_after_payload hd h1 h2 h3 h4 h5 h6 h7, ite_eq_right (differsFromExpected_false h8),
    ite_eq_right (Nat.not_lt.mpr h9), ite_eq_left h10]

theorem check_at_noReason (hd : decodeTx raw = .ok (f, a)) (h1 : f.chainId = c)
    (h2 : f.to ≠ []) (h3 : a = snd) (h4 : f.to = a) (h5 : f.value = 0) (h6 : f.accessList = [])
    (h7 : ∃ cm, parsePayload f.data = .ok cm) (h8 : ∀ x, e = some x → f.data = x)
    (h9 : calldataGas f.data ≤ f.gas) (h10 : f.maxPriorityFeePerGas ≤ f.maxFeePerGas)
    (h11 : f.chainId = 0) :
    check raw c snd e = .error .noReason := by
  obtain ⟨cm, h7⟩ := h7
  rw [check_after_payload hd h1 h2 h3 h4 h5 h6 h7, ite_eq_right (differsFromExpected_false h8),
    ite_eq_right (Nat.not_lt.mpr h9), ite_eq_right (Nat.not_lt.mpr h10), ite_eq_left h11]

theorem check_at_ok (hd : decodeTx raw = .ok (f, a)) (h1 : f.chainId = c)
    (h2 : f.to ≠ []) (h3 : a = snd) (h4 : f.to = a) (h5 : f.value = 0) (h6 : f.accessList = [])
    (h7 : ∃ cm, parsePayload f.data = .ok cm) (h8 : ∀ x, e = some x → f.data = x)
    (h9 : calldataGas f.data ≤ f.gas) (h10 : f.maxPriorityFeePerGas ≤ f.maxFeePerGas)
    (h11 : f.chainId ≠ 0) :
    check raw c snd e =
      .ok { raw := raw, hash := Keccak.keccak256 raw,
            intent := { chainId := f.chainId, sender := a, nonce := f.nonce,
                        gasLimit := f.gas, maxFeePerGas := f.maxFeePerGas,
                        maxPriorityFeePerGas := f.maxPriorityFeePerGas, data := f.data } } := by
  obtain ⟨cm, h7⟩ := h7
  rw [check_after_payload hd h1 h2 h3 h4 h5 h6 h7, ite_eq_right (differsFromExpected_false h8),
    ite_eq_right (Nat.not_lt.mpr h9), ite_eq_right (Nat.not_lt.mpr h10), ite_eq_right h11]

/-- On an input that `decodeTx` accepts, exactly one test of `check` fails first, or none does;
each case with what `check` returns. -/
theorem check_cases (hd : decodeTx raw = .ok (f, a)) :
    (f.chainId ≠ c ∧ check raw c snd e = .error (.reason .chain)) ∨
    ((f.chainId = c ∧ f.to = []) ∧ check raw c snd e = .error (.reason .recipient)) ∨
    ((f.chainId = c ∧ f.to ≠ [] ∧ a ≠ snd) ∧ check raw c snd e = .error (.reason .sender)) ∨
    ((f.chainId = c ∧ f.to ≠ [] ∧ a = snd ∧ f.to ≠ a) ∧
      check raw c snd e = .error (.reason .recipient)) ∨
    ((f.chainId = c ∧ f.to ≠ [] ∧ a = snd ∧ f.to = a ∧ f.value ≠ 0) ∧
      check raw c snd e = .error (.reason .value)) ∨
    ((f.chainId = c ∧ f.to ≠ [] ∧ a = snd ∧ f.to = a ∧ f.value = 0 ∧ f.accessList ≠ []) ∧
      check raw c snd e = .error (.reason .accessList)) ∨
    ((f.chainId = c ∧ f.to ≠ [] ∧ a = snd ∧ f.to = a ∧ f.value = 0 ∧ f.accessList = [] ∧
        ∃ r, parsePayload f.data = .error r) ∧
      check raw c snd e = .error (.reason .payload)) ∨
    ((f.chainId = c ∧ f.to ≠ [] ∧ a = snd ∧ f.to = a ∧ f.value = 0 ∧ f.accessList = [] ∧
        (∃ cm, parsePayload f.data = .ok cm) ∧ ∃ x, e = some x ∧ f.data ≠ x) ∧
      check raw c snd e = .error (.reason .commitment)) ∨
    ((f.chainId = c ∧ f.to ≠ [] ∧ a = snd ∧ f.to = a ∧ f.value = 0 ∧ f.accessList = [] ∧
        (∃ cm, parsePayload f.data = .ok cm) ∧ (∀ x, e = some x → f.data = x) ∧
        f.gas < calldataGas f.data) ∧
      check raw c snd e = .error (.reason .gas)) ∨
    ((f.chainId = c ∧ f.to ≠ [] ∧ a = snd ∧ f.to = a ∧ f.value = 0 ∧ f.accessList = [] ∧
        (∃ cm, parsePayload f.data = .ok cm) ∧ (∀ x, e = some x → f.data = x) ∧
        calldataGas f.data ≤ f.gas ∧ f.maxFeePerGas < f.maxPriorityFeePerGas) ∧
      check raw c snd e = .error (.reason .fees)) ∨
    ((f.chainId = c ∧ f.to ≠ [] ∧ a = snd ∧ f.to = a ∧ f.value = 0 ∧ f.accessList = [] ∧
        (∃ cm, parsePayload f.data = .ok cm) ∧ (∀ x, e = some x → f.data = x) ∧
        calldataGas f.data ≤ f.gas ∧ f.maxPriorityFeePerGas ≤ f.maxFeePerGas ∧ f.chainId = 0) ∧
      check raw c snd e = .error .noReason) ∨
    ((f.chainId = c ∧ f.to ≠ [] ∧ a = snd ∧ f.to = a ∧ f.value = 0 ∧ f.accessList = [] ∧
        (∃ cm, parsePayload f.data = .ok cm) ∧ (∀ x, e = some x → f.data = x) ∧
        calldataGas f.data ≤ f.gas ∧ f.maxPriorityFeePerGas ≤ f.maxFeePerGas ∧ f.chainId ≠ 0) ∧
      check raw c snd e =
        .ok { raw := raw, hash := Keccak.keccak256 raw,
              intent := { chainId := f.chainId, sender := a, nonce := f.nonce,
                          gasLimit := f.gas, maxFeePerGas := f.maxFeePerGas,
                          maxPriorityFeePerGas := f.maxPriorityFeePerGas, data := f.data } }) := by
  by_cases h1 : f.chainId = c
  case neg => exact Or.inl ⟨h1, check_at_chain hd h1⟩
  refine Or.inr ?_
  by_cases h2 : f.to = []
  · exact Or.inl ⟨⟨h1, h2⟩, check_at_recipient_empty hd h1 h2⟩
  refine Or.inr ?_
  by_cases h3 : a = snd
  case neg => exact Or.inl ⟨⟨h1, h2, h3⟩, check_at_sender hd h1 h2 h3⟩
  refine Or.inr ?_
  by_cases h4 : f.to = a
  case neg => exact Or.inl ⟨⟨h1, h2, h3, h4⟩, check_at_recipient_signer hd h1 h2 h3 h4⟩
  refine Or.inr ?_
  by_cases h5 : f.value = 0
  case neg => exact Or.inl ⟨⟨h1, h2, h3, h4, h5⟩, check_at_value hd h1 h2 h3 h4 h5⟩
  refine Or.inr ?_
  by_cases h6 : f.accessList = []
  case neg => exact Or.inl ⟨⟨h1, h2, h3, h4, h5, h6⟩, check_at_accessList hd h1 h2 h3 h4 h5 h6⟩
  refine Or.inr ?_
  have hp : (∃ r, parsePayload f.data = .error r) ∨ (∃ cm, parsePayload f.data = .ok cm) := by
    cases parsePayload f.data with
    | error r => exact Or.inl ⟨r, rfl⟩
    | ok cm => exact Or.inr ⟨cm, rfl⟩
  rcases hp with h7 | h7'
  · exact Or.inl ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, check_at_payload hd h1 h2 h3 h4 h5 h6 h7⟩
  · refine Or.inr ?_
    by_cases h8 : ∃ x, e = some x ∧ f.data ≠ x
    · exact Or.inl ⟨⟨h1, h2, h3, h4, h5, h6, h7', h8⟩,
        check_at_commitment hd h1 h2 h3 h4 h5 h6 h7' h8⟩
    have h8' : ∀ x, e = some x → f.data = x := fun x hx =>
      Classical.byContradiction fun hne => h8 ⟨x, hx, hne⟩
    refine Or.inr ?_
    by_cases h9 : f.gas < calldataGas f.data
    · exact Or.inl ⟨⟨h1, h2, h3, h4, h5, h6, h7', h8', h9⟩,
        check_at_gas hd h1 h2 h3 h4 h5 h6 h7' h8' h9⟩
    have h9' : calldataGas f.data ≤ f.gas := Nat.not_lt.mp h9
    refine Or.inr ?_
    by_cases h10 : f.maxFeePerGas < f.maxPriorityFeePerGas
    · exact Or.inl ⟨⟨h1, h2, h3, h4, h5, h6, h7', h8', h9', h10⟩,
        check_at_fees hd h1 h2 h3 h4 h5 h6 h7' h8' h9' h10⟩
    have h10' : f.maxPriorityFeePerGas ≤ f.maxFeePerGas := Nat.not_lt.mp h10
    refine Or.inr ?_
    by_cases h11 : f.chainId = 0
    · exact Or.inl ⟨⟨h1, h2, h3, h4, h5, h6, h7', h8', h9', h10', h11⟩,
        check_at_noReason hd h1 h2 h3 h4 h5 h6 h7' h8' h9' h10' h11⟩
    · exact Or.inr ⟨⟨h1, h2, h3, h4, h5, h6, h7', h8', h9', h10', h11⟩,
        check_at_ok hd h1 h2 h3 h4 h5 h6 h7' h8' h9' h10' h11⟩

end leaves

/-! ## Requirement R6.4: each refusal of `check`, exactly when -/

/-- **R6.4.1** `check` refuses with `encoding` exactly when `decodeTx` does. -/
theorem check_encoding_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    check raw c snd e = .error (.reason .encoding) ↔ decodeTx raw = .error .encoding := by
  constructor
  · intro h
    cases hd : decodeTx raw with
    | error r => rw [check_of_decodeTx_error hd] at h; cases h; rfl
    | ok p =>
      obtain ⟨f, a⟩ := p
      rcases check_cases (snd := snd) (e := e) hd with ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ |
        ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ <;>
        rw [hr] at h <;> cases h
  · exact check_of_decodeTx_error

/-- **R6.4.2** `check` refuses with `type` exactly when `decodeTx` does. -/
theorem check_type_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    check raw c snd e = .error (.reason .type) ↔ decodeTx raw = .error .type := by
  constructor
  · intro h
    cases hd : decodeTx raw with
    | error r => rw [check_of_decodeTx_error hd] at h; cases h; rfl
    | ok p =>
      obtain ⟨f, a⟩ := p
      rcases check_cases (snd := snd) (e := e) hd with ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ |
        ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ <;>
        rw [hr] at h <;> cases h
  · exact check_of_decodeTx_error

/-- **R6.4.3** `check` refuses with `signature` exactly when `decodeTx` does. -/
theorem check_signature_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    check raw c snd e = .error (.reason .signature) ↔ decodeTx raw = .error .signature := by
  constructor
  · intro h
    cases hd : decodeTx raw with
    | error r => rw [check_of_decodeTx_error hd] at h; cases h; rfl
    | ok p =>
      obtain ⟨f, a⟩ := p
      rcases check_cases (snd := snd) (e := e) hd with ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ |
        ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ <;>
        rw [hr] at h <;> cases h
  · exact check_of_decodeTx_error

/-- **R6.4.4** `check` refuses with `chain` exactly when `decodeTx` accepts the input, with fields
`f` and address `a`, and `f`'s chain id is not `c`. -/
theorem check_chain_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    check raw c snd e = .error (.reason .chain) ↔
      ∃ f a, decodeTx raw = .ok (f, a) ∧ f.chainId ≠ c := by
  constructor
  · intro h
    cases hd : decodeTx raw with
    | error r =>
      rw [check_of_decodeTx_error hd] at h
      rcases decodeTx_error_cases hd with rfl | rfl | rfl <;> cases h
    | ok p =>
      obtain ⟨f, a⟩ := p
      rcases check_cases (snd := snd) (e := e) hd with ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ |
        ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ |
        ⟨hc, hr⟩ <;> rw [hr] at h <;> first | (cases h; done) | exact ⟨f, a, rfl, hc⟩
  · rintro ⟨f, a, hd, h1⟩
    exact check_at_chain hd h1

/-- **R6.4.5** `check` refuses with `recipient` exactly when `decodeTx` accepts the input, with
fields `f` and address `a`, `f`'s chain id is `c`, and either `to` is empty, or `a` is `snd` and
`to` is not `a`. -/
theorem check_recipient_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    check raw c snd e = .error (.reason .recipient) ↔
      ∃ f a, decodeTx raw = .ok (f, a) ∧ f.chainId = c ∧ (f.to = [] ∨ (a = snd ∧ f.to ≠ a)) := by
  constructor
  · intro h
    cases hd : decodeTx raw with
    | error r =>
      rw [check_of_decodeTx_error hd] at h
      rcases decodeTx_error_cases hd with rfl | rfl | rfl <;> cases h
    | ok p =>
      obtain ⟨f, a⟩ := p
      rcases check_cases (snd := snd) (e := e) hd with ⟨-, hr⟩ | ⟨⟨h1, h2⟩, hr⟩ | ⟨-, hr⟩ |
        ⟨⟨h1, -, h3, h4⟩, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ | ⟨-, hr⟩ |
        ⟨-, hr⟩ | ⟨-, hr⟩ <;> rw [hr] at h <;> first | (cases h; done) | skip
      · exact ⟨f, a, rfl, h1, Or.inl h2⟩
      · exact ⟨f, a, rfl, h1, Or.inr ⟨h3, h4⟩⟩
  · rintro ⟨f, a, hd, h1, h2 | ⟨h3, h4⟩⟩
    · exact check_at_recipient_empty hd h1 h2
    · by_cases h2 : f.to = []
      · exact check_at_recipient_empty hd h1 h2
      · exact check_at_recipient_signer hd h1 h2 h3 h4

/-- **R6.4.6** `check` refuses with `sender` exactly when `decodeTx` accepts the input, with
fields `f` and address `a`, `f`'s chain id is `c`, `to` is not empty, and `a` is not `snd`. -/
theorem check_sender_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    check raw c snd e = .error (.reason .sender) ↔
      ∃ f a, decodeTx raw = .ok (f, a) ∧ f.chainId = c ∧ f.to ≠ [] ∧ a ≠ snd := by
  constructor
  · intro h
    cases hd : decodeTx raw with
    | error r =>
      rw [check_of_decodeTx_error hd] at h
      rcases decodeTx_error_cases hd with rfl | rfl | rfl <;> cases h
    | ok p =>
      obtain ⟨f, a⟩ := p
      rcases check_cases (snd := snd) (e := e) hd with ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ |
        ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ |
        ⟨hc, hr⟩ <;> rw [hr] at h <;> first | (cases h; done) | exact ⟨f, a, rfl, hc⟩
  · rintro ⟨f, a, hd, h1, h2, h3⟩
    exact check_at_sender hd h1 h2 h3

/-- **R6.4.7** `check` refuses with `value` exactly when `decodeTx` accepts the input, with fields
`f` and address `a`, the tests before pass (the chain id is `c`, `to` is not empty, `a` is `snd`,
`to` is `a`), and the value is not 0. -/
theorem check_value_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    check raw c snd e = .error (.reason .value) ↔
      ∃ f a, decodeTx raw = .ok (f, a) ∧ f.chainId = c ∧ f.to ≠ [] ∧ a = snd ∧ f.to = a ∧
        f.value ≠ 0 := by
  constructor
  · intro h
    cases hd : decodeTx raw with
    | error r =>
      rw [check_of_decodeTx_error hd] at h
      rcases decodeTx_error_cases hd with rfl | rfl | rfl <;> cases h
    | ok p =>
      obtain ⟨f, a⟩ := p
      rcases check_cases (snd := snd) (e := e) hd with ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ |
        ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ |
        ⟨hc, hr⟩ <;> rw [hr] at h <;> first | (cases h; done) | exact ⟨f, a, rfl, hc⟩
  · rintro ⟨f, a, hd, h1, h2, h3, h4, h5⟩
    exact check_at_value hd h1 h2 h3 h4 h5

/-- **R6.4.8** `check` refuses with `accessList` exactly when `decodeTx` accepts the input, with
fields `f` and address `a`, the tests before pass (as in R6.4.7, and the value is 0), and the
access list is not empty. -/
theorem check_accessList_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    check raw c snd e = .error (.reason .accessList) ↔
      ∃ f a, decodeTx raw = .ok (f, a) ∧ f.chainId = c ∧ f.to ≠ [] ∧ a = snd ∧ f.to = a ∧
        f.value = 0 ∧ f.accessList ≠ [] := by
  constructor
  · intro h
    cases hd : decodeTx raw with
    | error r =>
      rw [check_of_decodeTx_error hd] at h
      rcases decodeTx_error_cases hd with rfl | rfl | rfl <;> cases h
    | ok p =>
      obtain ⟨f, a⟩ := p
      rcases check_cases (snd := snd) (e := e) hd with ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ |
        ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ |
        ⟨hc, hr⟩ <;> rw [hr] at h <;> first | (cases h; done) | exact ⟨f, a, rfl, hc⟩
  · rintro ⟨f, a, hd, h1, h2, h3, h4, h5, h6⟩
    exact check_at_accessList hd h1 h2 h3 h4 h5 h6

/-- **R6.4.9** `check` refuses with `payload` exactly when `decodeTx` accepts the input, with
fields `f` and address `a`, the tests before pass (as in R6.4.8, and the access list is empty),
and `parsePayload` refuses the data. -/
theorem check_payload_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    check raw c snd e = .error (.reason .payload) ↔
      ∃ f a, decodeTx raw = .ok (f, a) ∧ f.chainId = c ∧ f.to ≠ [] ∧ a = snd ∧ f.to = a ∧
        f.value = 0 ∧ f.accessList = [] ∧ ∃ r, parsePayload f.data = .error r := by
  constructor
  · intro h
    cases hd : decodeTx raw with
    | error r =>
      rw [check_of_decodeTx_error hd] at h
      rcases decodeTx_error_cases hd with rfl | rfl | rfl <;> cases h
    | ok p =>
      obtain ⟨f, a⟩ := p
      rcases check_cases (snd := snd) (e := e) hd with ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ |
        ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ |
        ⟨hc, hr⟩ <;> rw [hr] at h <;> first | (cases h; done) | exact ⟨f, a, rfl, hc⟩
  · rintro ⟨f, a, hd, h1, h2, h3, h4, h5, h6, h7⟩
    exact check_at_payload hd h1 h2 h3 h4 h5 h6 h7

/-- **R6.4.10** `check` refuses with `commitment` exactly when `decodeTx` accepts the input, with
fields `f` and address `a`, the tests before pass (as in R6.4.9, and `parsePayload` accepts the
data), and an expected payload `x` is given that differs from the data. -/
theorem check_commitment_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    check raw c snd e = .error (.reason .commitment) ↔
      ∃ f a, decodeTx raw = .ok (f, a) ∧ f.chainId = c ∧ f.to ≠ [] ∧ a = snd ∧ f.to = a ∧
        f.value = 0 ∧ f.accessList = [] ∧ (∃ cm, parsePayload f.data = .ok cm) ∧
        ∃ x, e = some x ∧ f.data ≠ x := by
  constructor
  · intro h
    cases hd : decodeTx raw with
    | error r =>
      rw [check_of_decodeTx_error hd] at h
      rcases decodeTx_error_cases hd with rfl | rfl | rfl <;> cases h
    | ok p =>
      obtain ⟨f, a⟩ := p
      rcases check_cases (snd := snd) (e := e) hd with ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ |
        ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ |
        ⟨hc, hr⟩ <;> rw [hr] at h <;> first | (cases h; done) | exact ⟨f, a, rfl, hc⟩
  · rintro ⟨f, a, hd, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact check_at_commitment hd h1 h2 h3 h4 h5 h6 h7 h8

/-- **R6.4.11** `check` refuses with `gas` exactly when `decodeTx` accepts the input, with fields
`f` and address `a`, the tests before pass (as in R6.4.10, and the data is the expected payload
whenever one is given), and the gas limit is below `calldataGas` of the data. -/
theorem check_gas_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    check raw c snd e = .error (.reason .gas) ↔
      ∃ f a, decodeTx raw = .ok (f, a) ∧ f.chainId = c ∧ f.to ≠ [] ∧ a = snd ∧ f.to = a ∧
        f.value = 0 ∧ f.accessList = [] ∧ (∃ cm, parsePayload f.data = .ok cm) ∧
        (∀ x, e = some x → f.data = x) ∧ f.gas < calldataGas f.data := by
  constructor
  · intro h
    cases hd : decodeTx raw with
    | error r =>
      rw [check_of_decodeTx_error hd] at h
      rcases decodeTx_error_cases hd with rfl | rfl | rfl <;> cases h
    | ok p =>
      obtain ⟨f, a⟩ := p
      rcases check_cases (snd := snd) (e := e) hd with ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ |
        ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ |
        ⟨hc, hr⟩ <;> rw [hr] at h <;> first | (cases h; done) | exact ⟨f, a, rfl, hc⟩
  · rintro ⟨f, a, hd, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact check_at_gas hd h1 h2 h3 h4 h5 h6 h7 h8 h9

/-- **R6.4.12** `check` refuses with `fees` exactly when `decodeTx` accepts the input, with fields
`f` and address `a`, the tests before pass (as in R6.4.11, and the gas limit is at least
`calldataGas` of the data), and the maximum fee is below the priority fee. -/
theorem check_fees_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    check raw c snd e = .error (.reason .fees) ↔
      ∃ f a, decodeTx raw = .ok (f, a) ∧ f.chainId = c ∧ f.to ≠ [] ∧ a = snd ∧ f.to = a ∧
        f.value = 0 ∧ f.accessList = [] ∧ (∃ cm, parsePayload f.data = .ok cm) ∧
        (∀ x, e = some x → f.data = x) ∧ calldataGas f.data ≤ f.gas ∧
        f.maxFeePerGas < f.maxPriorityFeePerGas := by
  constructor
  · intro h
    cases hd : decodeTx raw with
    | error r =>
      rw [check_of_decodeTx_error hd] at h
      rcases decodeTx_error_cases hd with rfl | rfl | rfl <;> cases h
    | ok p =>
      obtain ⟨f, a⟩ := p
      rcases check_cases (snd := snd) (e := e) hd with ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ |
        ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ |
        ⟨hc, hr⟩ <;> rw [hr] at h <;> first | (cases h; done) | exact ⟨f, a, rfl, hc⟩
  · rintro ⟨f, a, hd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact check_at_fees hd h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

/-- **R6.4.13** `check` refuses with no reason code exactly when `decodeTx` accepts the input,
with fields `f` and address `a`, every test with a reason code passes (as in R6.4.12, and the
priority fee is at most the maximum fee), and the chain id is 0 (where the Python
raises a plain `ValueError`). -/
theorem check_noReason_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    check raw c snd e = .error .noReason ↔
      ∃ f a, decodeTx raw = .ok (f, a) ∧ f.chainId = c ∧ f.to ≠ [] ∧ a = snd ∧ f.to = a ∧
        f.value = 0 ∧ f.accessList = [] ∧ (∃ cm, parsePayload f.data = .ok cm) ∧
        (∀ x, e = some x → f.data = x) ∧ calldataGas f.data ≤ f.gas ∧
        f.maxPriorityFeePerGas ≤ f.maxFeePerGas ∧ f.chainId = 0 := by
  constructor
  · intro h
    cases hd : decodeTx raw with
    | error r =>
      rw [check_of_decodeTx_error hd] at h
      cases h
    | ok p =>
      obtain ⟨f, a⟩ := p
      rcases check_cases (snd := snd) (e := e) hd with ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ |
        ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩ |
        ⟨hc, hr⟩ <;> rw [hr] at h <;> first | (cases h; done) | exact ⟨f, a, rfl, hc⟩
  · rintro ⟨f, a, hd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact check_at_noReason hd h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11

end Checker.Transaction

end
