module

public import CODE.Checker.Transaction
public import PROOF.Checker.RlpLemmas
public import PROOF.Checker.ProtocolLemmas

public section

namespace Checker.Transaction

/-! ## The loops -/

theorem keysToItems_eq (ks : List (List UInt8)) (acc : List Rlp.Item) :
    keysToItems ks acc = acc.reverse ++ ks.map Rlp.Item.bytes := by
  induction ks generalizing acc with
  | nil => simp [keysToItems]
  | cons k ks ih => simp [keysToItems, ih]

theorem entriesToItems_eq (es : List AccessEntry) (acc : List Rlp.Item) :
    entriesToItems es acc = acc.reverse ++ es.map (fun e =>
      Rlp.Item.list [.bytes e.address, .list (e.storageKeys.map Rlp.Item.bytes)]) := by
  induction es generalizing acc with
  | nil => simp [entriesToItems]
  | cons e es ih => simp [entriesToItems, ih, keysToItems_eq]

theorem accessListItem_eq (al : List AccessEntry) :
    accessListItem al = .list (al.map (fun e =>
      Rlp.Item.list [.bytes e.address, .list (e.storageKeys.map Rlp.Item.bytes)])) := by
  simp [accessListItem, entriesToItems_eq]

/-- The item that `Listed.signed` encodes (`itemOfTx`) has its lists nested at most 4 deep (the
fields, the access list, an entry, its keys): the bound of the third call site of `Rlp.encode`. -/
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

theorem keysOfItems_some {is : List Rlp.Item} {acc ks : List (List UInt8)}
    (h : keysOfItems is acc = some ks) :
    ∃ ks', ks = acc.reverse ++ ks' ∧ is = ks'.map Rlp.Item.bytes := by
  induction is generalizing acc with
  | nil =>
    simp only [keysOfItems, Option.some.injEq] at h
    exact ⟨[], by simp [h], rfl⟩
  | cons i is ih =>
    cases i with
    | bytes k =>
      simp only [keysOfItems] at h
      split at h
      · obtain ⟨ks', h1, h2⟩ := ih h
        exact ⟨k :: ks', by simp [h1], by simp [h2]⟩
      · cases h
    | list _ => simp [keysOfItems] at h

theorem entriesOfItems_some {is : List Rlp.Item} {acc es : List AccessEntry}
    (h : entriesOfItems is acc = some es) :
    ∃ es', es = acc.reverse ++ es' ∧ is = es'.map (fun e =>
      Rlp.Item.list [.bytes e.address, .list (e.storageKeys.map Rlp.Item.bytes)]) := by
  induction is generalizing acc with
  | nil =>
    simp only [entriesOfItems, Option.some.injEq] at h
    exact ⟨[], by simp [h], rfl⟩
  | cons i is ih =>
    rcases i with b | l
    · simp [entriesOfItems] at h
    rcases l with _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, l⟩⟩⟩
    · simp [entriesOfItems] at h
    · simp [entriesOfItems] at h
    · rcases i1 with a | l1 <;> rcases i2 with b2 | ks
      · simp [entriesOfItems] at h
      · by_cases ha : a.length = 20
        · cases hk : keysOfItems ks [] with
          | none => simp [entriesOfItems, ha, hk] at h
          | some keys =>
            simp only [entriesOfItems, ha, hk, ↓reduceIte] at h
            obtain ⟨es', h1, h2⟩ := ih h
            obtain ⟨ks', hks, hks'⟩ := keysOfItems_some hk
            simp only [List.reverse_nil, List.nil_append] at hks
            subst hks
            refine ⟨{ address := a, storageKeys := keys } :: es', by simp [h1], ?_⟩
            simp [h2, hks']
        · simp [entriesOfItems, ha] at h
      · simp [entriesOfItems] at h
      · simp [entriesOfItems] at h
    · simp [entriesOfItems] at h

theorem bytesEq_iff (a b : List UInt8) : bytesEq a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [bytesEq]
  | cons x xs ih =>
    cases b with
    | nil => simp [bytesEq]
    | cons y ys =>
      simp only [bytesEq, List.cons.injEq]
      split
      · rename_i hxy; simp [hxy, ih]
      · rename_i hxy; simp [hxy]

theorem countBytes_eq (d : List UInt8) (zeros others : Nat) :
    countBytes d zeros others = (zeros + d.count 0, others + (d.length - d.count 0)) := by
  induction d generalizing zeros others with
  | nil => simp [countBytes]
  | cons x xs ih =>
    have hle := List.count_le_length (a := (0 : UInt8)) (l := xs)
    by_cases hx : x = 0
    · simp only [countBytes, hx, ↓reduceIte, ih, List.count_cons, beq_self_eq_true, List.length_cons]
      simp; omega
    · simp only [countBytes, hx, ↓reduceIte, ih, List.count_cons, List.length_cons]
      simp [hx]; omega

/-! ## The fields of an item -/

theorem natField_some {i : Rlp.Item} {k : Nat} (h : natField i = some k) :
    i = .bytes (Rlp.natBytes k) := by
  cases i with
  | bytes b => simp only [natField] at h; rw [(Rlp.natOf_eq_some_iff b k).mp h]
  | list _ => simp [natField] at h

theorem toField_some {i : Rlp.Item} {t : List UInt8} (h : toField i = some t) :
    i = .bytes t ∧ (t.length = 0 ∨ t.length = 20) := by
  cases i with
  | bytes b => simp only [toField] at h; split at h <;> simp_all
  | list _ => simp [toField] at h

theorem dataField_some {i : Rlp.Item} {t : List UInt8} (h : dataField i = some t) :
    i = .bytes t := by
  cases i with
  | bytes b => simp_all [dataField]
  | list _ => simp [dataField] at h

theorem accessListField_some {i : Rlp.Item} {al : List AccessEntry}
    (h : accessListField i = some al) : i = accessListItem al := by
  cases i with
  | bytes _ => simp [accessListField] at h
  | list es =>
    simp only [accessListField] at h
    obtain ⟨es', h1, h2⟩ := entriesOfItems_some h
    simp only [List.reverse_nil, List.nil_append] at h1
    subst h1
    rw [accessListItem_eq, h2]

/-- An item that `txOfItem` reads is exactly the item of the fields it reads. -/
theorem txOfItem_some {i : Rlp.Item} {f : TxFields} (h : txOfItem i = some f) :
    itemOfTx f = i := by
  unfold txOfItem at h
  split at h
  · split at h
    · rename_i chainId nonce tip fee gas to value data al v r s h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      cases h
      simp only [itemOfTx]
      rw [natField_some h0, natField_some h1, natField_some h2, natField_some h3, natField_some h4,
        (toField_some h5).1, natField_some h6, dataField_some h7, accessListField_some h8,
        natField_some h9, natField_some h10, natField_some h11]
    · cases h
  · cases h

/-! ## decodeTx -/

/-- What `decodeTx` accepts, test by test. -/
theorem decodeTx_ok {raw : List UInt8} {f : TxFields} {a : List UInt8}
    (h : decodeTx raw = .ok (f, a)) :
    2 ≤ raw.length ∧ raw.length ≤ 512 ∧
    ∃ rest item, raw = 2 :: rest ∧ Rlp.decode rest = some item ∧ txOfItem item = some f ∧
      f.v < 2 ∧ 0 < f.r ∧ f.r < Secp256k1.n ∧ 0 < f.s ∧ f.s ≤ Secp256k1.n / 2 ∧
      ∃ qx qy, Secp256k1.recover f.r f.s f.v (signingHash f) = some (qx, qy) ∧
        Secp256k1.address qx qy = a := by
  unfold decodeTx at h
  split at h
  · cases h
  · rename_i hlen
    split at h
    · cases h
    · rename_i b0 rest
      split at h
      · cases h
      · rename_i hb0
        split at h
        · cases h
        · rename_i item hdec
          split at h
          · cases h
          · rename_i f' htx
            split at h
            · cases h
            · rename_i hrs
              split at h
              · cases h
              · rename_i hsig
                split at h
                · cases h
                · rename_i qx qy hrec
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have hb : b0 = 2 := by simpa using hb0
                  subst hb
                  refine ⟨by omega, by omega, rest, item, rfl, hdec, htx, by omega, by omega, by omega,
                    by omega, by omega, qx, qy, hrec, rfl⟩

/-! ## check -/

/-- What `check` accepts, test by test. -/
theorem check_ok {raw : List UInt8} {c : Nat} {snd : List UInt8} {e : Option (List UInt8)}
    {t : Checked} (h : check raw c snd e = .ok t) :
    ∃ f, decodeTx raw = .ok (f, snd) ∧ f.chainId = c ∧ f.to.length = 20 ∧ f.to = snd ∧
      f.value = 0 ∧ f.accessList = [] ∧ (∃ cm, parsePayload f.data = .ok cm) ∧
      differsFromExpected f.data e = false ∧ calldataGas f.data ≤ f.gas ∧
      f.maxPriorityFeePerGas ≤ f.maxFeePerGas ∧ c ≠ 0 ∧
      t = { raw := raw, hash := Keccak.keccak256 raw,
            intent := { chainId := c, sender := snd, nonce := f.nonce, gasLimit := f.gas,
                        maxFeePerGas := f.maxFeePerGas,
                        maxPriorityFeePerGas := f.maxPriorityFeePerGas, data := f.data } } := by
  unfold check at h
  split at h
  · cases h
  · rename_i f recovered hdec
    split at h
    · cases h
    rename_i hc
    split at h
    · cases h
    rename_i hto
    split at h
    · cases h
    rename_i hsnd
    split at h
    · cases h
    rename_i hrec
    split at h
    · cases h
    rename_i hval
    split at h
    · cases h
    rename_i hal
    split at h
    · cases h
    rename_i cm hpay
    split at h
    · cases h
    rename_i hdiff
    split at h
    · cases h
    rename_i hgas
    split at h
    · cases h
    rename_i hfee
    split at h
    · cases h
    rename_i hzero
    simp only [Except.ok.injEq] at h
    have hc' : f.chainId = c := by simpa using hc
    have hsnd' : recovered = snd := (bytesEq_iff _ _).mp (by simpa using hsnd)
    have hrec' : f.to = recovered := (bytesEq_iff _ _).mp (by simpa using hrec)
    subst hsnd'
    refine ⟨f, hdec, hc', by omega, hrec', by simpa using hval, ?_, ⟨cm, hpay⟩,
      by simpa using hdiff, by omega, by omega, by omega, ?_⟩
    · exact List.eq_nil_of_length_eq_zero (by simpa using hal)
    · rw [← h, hc']

/-! ## Requirement 5: what `decodeTx` accepts is canonical -/

/-- **R5.4** (proved here; the join writes it into `Checker/Requirements.lean`). Bytes that
`decodeTx` accepts are exactly the byte 2 followed by the canonical RLP encoding (`Rlp.encode`)
of the 12 fields it returns, as `itemOfTx` lays them out. -/
theorem decodeTx_eq_encode {raw : List UInt8} {f : TxFields} {a : List UInt8}
    (h : decodeTx raw = .ok (f, a)) : raw = 2 :: Rlp.encode (itemOfTx f) := by
  obtain ⟨_, _, rest, item, rfl, hdec, htx, -⟩ := decodeTx_ok h
  rw [txOfItem_some htx, Rlp.encode_of_decode rest item hdec]

/-! ## Requirement 6: what the signature signs -/

/-- The item of the 12 fields is the list of the nine items that `signingHash` hashes, followed
by the items of `v`, `r` and `s`. True of every `f`, by unfolding the two layouts. -/
theorem itemOfTx_eq_unsignedItem (f : TxFields) :
    ∃ xs : List Rlp.Item, xs.length = 9 ∧
      itemOfTx f = .list (xs ++ [.bytes (Rlp.natBytes f.v), .bytes (Rlp.natBytes f.r),
        .bytes (Rlp.natBytes f.s)]) ∧
      unsignedItem f = .list xs := by
  refine ⟨[.bytes (Rlp.natBytes f.chainId), .bytes (Rlp.natBytes f.nonce),
    .bytes (Rlp.natBytes f.maxPriorityFeePerGas), .bytes (Rlp.natBytes f.maxFeePerGas),
    .bytes (Rlp.natBytes f.gas), .bytes f.to, .bytes (Rlp.natBytes f.value), .bytes f.data,
    accessListItem f.accessList], rfl, rfl, rfl⟩

/-- **R6.6** (proved here; for `Checker/Requirements.lean`). Bytes that `decodeTx` accepts with
the fields `f` are the byte 2 followed by `Rlp.encode` of a list of 12 items, whose first nine,
as a list, are what `signingHash f` hashes, and whose last three are the items of the
signature's `v`, `r` and `s`; the 12 items are those of `itemOfTx f`. -/
theorem decodeTx_signed_fields {raw : List UInt8} {f : TxFields} {a : List UInt8}
    (h : decodeTx raw = .ok (f, a)) :
    ∃ xs : List Rlp.Item, xs.length = 9 ∧
      itemOfTx f = .list (xs ++ [.bytes (Rlp.natBytes f.v), .bytes (Rlp.natBytes f.r),
        .bytes (Rlp.natBytes f.s)]) ∧
      raw = 2 :: Rlp.encode (.list (xs ++ [.bytes (Rlp.natBytes f.v), .bytes (Rlp.natBytes f.r),
        .bytes (Rlp.natBytes f.s)])) ∧
      signingHash f = natOfBytes (Keccak.keccak256 (2 :: Rlp.encode (.list xs))) := by
  obtain ⟨xs, hlen, hitem, hu⟩ := itemOfTx_eq_unsignedItem f
  refine ⟨xs, hlen, hitem, ?_, ?_⟩
  · rw [decodeTx_eq_encode h, hitem]
  · rw [signingHash, hu]

/-! ## Requirement 6, the core half: what `check` accepts -/

/-- **R6.1** (proved here; for `Checker/Requirements.lean`). If `check` accepts `raw` for chain
`c`, sender `snd` and the expected payload `e`, then `decodeTx` accepts it with fields `f` and
sender `snd`, and: `raw` is the byte 2 followed by the canonical RLP encoding of `f` and has at
most 512 bytes; `f`'s chain id is `c`, which is not 0; `snd` has 20 bytes and is `f`'s
recipient; the value is 0; the access list is empty; the data is `e` and parses as a protocol
payload; the gas is at least `calldataGas` of the data; the priority fee is at most the
maximum fee; `v < 2`, `0 < r < n` and `0 < s ≤ n / 2`; `Secp256k1.recover` gives a point
`(qx, qy)` for `r`, `s`, `v` and `signingHash f`, whose `Secp256k1.address` is `snd`; and the
result is `raw`, its hash `Keccak.keccak256 raw` and the intent of `f`'s chain id, nonce, gas,
fees and data with the sender `snd`. `Keccak.keccak256` is the vendored FIPS 202 specification's
Keccak-256 (MK1 of the Mathlib package); what `recover` returning a point means in the curve's
group is the Mathlib half (R6.2, MR1). -/
theorem check_some_ok {raw : List UInt8} {c : Nat} {snd e : List UInt8} {t : Checked}
    (h : check raw c snd (some e) = .ok t) :
    ∃ f, decodeTx raw = .ok (f, snd) ∧
      raw = 2 :: Rlp.encode (itemOfTx f) ∧ raw.length ≤ 512 ∧
      f.chainId = c ∧ c ≠ 0 ∧
      snd.length = 20 ∧ f.to = snd ∧
      f.value = 0 ∧ f.accessList = [] ∧
      f.data = e ∧ (∃ cm, parsePayload f.data = .ok cm) ∧
      calldataGas f.data ≤ f.gas ∧
      f.maxPriorityFeePerGas ≤ f.maxFeePerGas ∧
      f.v < 2 ∧ 0 < f.r ∧ f.r < Secp256k1.n ∧ 0 < f.s ∧ f.s ≤ Secp256k1.n / 2 ∧
      (∃ qx qy, Secp256k1.recover f.r f.s f.v (signingHash f) = some (qx, qy) ∧
        Secp256k1.address qx qy = snd) ∧
      t = { raw := raw, hash := Keccak.keccak256 raw,
            intent := { chainId := c, sender := snd, nonce := f.nonce, gasLimit := f.gas,
                        maxFeePerGas := f.maxFeePerGas,
                        maxPriorityFeePerGas := f.maxPriorityFeePerGas, data := e } } := by
  obtain ⟨f, hdec, hc, hlen, hto, hval, hal, hpay, hdiff, hgas, hfee, hc0, rfl⟩ := check_ok h
  have hdata : f.data = e := by
    simpa [differsFromExpected, bytesEq_iff] using hdiff
  obtain ⟨hlo, hhi, rest, item, hraw, hdec', htx, hv, hr0, hrn, hs0, hsn, hrec⟩ := decodeTx_ok hdec
  refine ⟨f, hdec, decodeTx_eq_encode hdec, hhi, hc, hc0, hto ▸ hlen, hto, hval, hal, hdata, hpay,
    hgas, hfee, hv, hr0, hrn, hs0, hsn, hrec, ?_⟩
  rw [hdata]

/-- **R6.1b** (proved here; for `Checker/Requirements.lean`). The same as R6.1 when no payload is
expected, without "the data is `e`": the data still parses as a protocol payload, and the
intent holds `f`'s data. -/
theorem check_none_ok {raw : List UInt8} {c : Nat} {snd : List UInt8} {t : Checked}
    (h : check raw c snd none = .ok t) :
    ∃ f, decodeTx raw = .ok (f, snd) ∧
      raw = 2 :: Rlp.encode (itemOfTx f) ∧ raw.length ≤ 512 ∧
      f.chainId = c ∧ c ≠ 0 ∧
      snd.length = 20 ∧ f.to = snd ∧
      f.value = 0 ∧ f.accessList = [] ∧
      (∃ cm, parsePayload f.data = .ok cm) ∧
      calldataGas f.data ≤ f.gas ∧
      f.maxPriorityFeePerGas ≤ f.maxFeePerGas ∧
      f.v < 2 ∧ 0 < f.r ∧ f.r < Secp256k1.n ∧ 0 < f.s ∧ f.s ≤ Secp256k1.n / 2 ∧
      (∃ qx qy, Secp256k1.recover f.r f.s f.v (signingHash f) = some (qx, qy) ∧
        Secp256k1.address qx qy = snd) ∧
      t = { raw := raw, hash := Keccak.keccak256 raw,
            intent := { chainId := c, sender := snd, nonce := f.nonce, gasLimit := f.gas,
                        maxFeePerGas := f.maxFeePerGas,
                        maxPriorityFeePerGas := f.maxPriorityFeePerGas, data := f.data } } := by
  obtain ⟨f, hdec, hc, hlen, hto, hval, hal, hpay, -, hgas, hfee, hc0, rfl⟩ := check_ok h
  obtain ⟨hlo, hhi, rest, item, hraw, hdec', htx, hv, hr0, hrn, hs0, hsn, hrec⟩ := decodeTx_ok hdec
  exact ⟨f, hdec, decodeTx_eq_encode hdec, hhi, hc, hc0, hto ▸ hlen, hto, hval, hal, hpay,
    hgas, hfee, hv, hr0, hrn, hs0, hsn, hrec, rfl⟩

/-! ## Requirement 7: gas -/

/-- **R7.2** (proved here; for `Checker/Requirements.lean`). `calldataGas d` is 21,000, plus 10
for each zero byte of `d`, plus 40 for each other byte: the EIP-7623 floor is never below the
standard cost, so the larger of the two is always the floor. -/
theorem calldataGas_eq (d : List UInt8) :
    calldataGas d = 21000 + 10 * d.count 0 + 40 * (d.length - d.count 0) := by
  have hle := List.count_le_length (a := (0 : UInt8)) (l := d)
  simp only [calldataGas, countBytes_eq, Nat.zero_add]
  rw [Nat.max_def]
  split <;> omega

/-- Neither hexadecimal digit of a byte is the zero byte. -/
theorem hexDigit_ne_zero (b : UInt8) : hexDigit (b / 16) ≠ 0 ∧ hexDigit (b % 16) ≠ 0 :=
  forall_uint8 (P := fun b => hexDigit (b / 16) ≠ 0 ∧ hexDigit (b % 16) ≠ 0)
    (by decide +kernel) b

theorem hexEncode_ne_zero (c : List UInt8) : ∀ x ∈ hexEncode c, x ≠ 0 := by
  induction c with
  | nil => simp [hexEncode]
  | cons b bs ih =>
    intro x hx
    simp only [hexEncode, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact (hexDigit_ne_zero b).1
    · exact (hexDigit_ne_zero b).2
    · exact ih x hx

/-- **R7.1** (proved here; for `Checker/Requirements.lean`). The gas of every payload is 24,240:
its 81 bytes are all non-zero. -/
theorem calldataGas_payload {c p : List UInt8} (h : payload c = .ok p) :
    calldataGas p = 24240 := by
  have hlen := payload_length h
  obtain ⟨_, rfl⟩ := payload_eq_ok h
  have h0 : (payloadPrefix ++ hexEncode c).count 0 = 0 := by
    rw [List.count_eq_zero]
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact absurd hm (by decide)
    · exact hexEncode_ne_zero c 0 hm rfl
  rw [calldataGas_eq, h0, hlen]

/-! ## The depth of what `signingHash` encodes -/

theorem unsignedItem_depth (f : TxFields) : (unsignedItem f).depth ≤ 4 := by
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
  simp only [unsignedItem, Rlp.depth_list, Rlp.Item.depthList, Rlp.depth_bytes]
  omega

end Checker.Transaction

end

@[expose] public section

namespace Checker.Transaction

deriving instance DecidableEq for AccessEntry
deriving instance DecidableEq for TxFields
deriving instance DecidableEq for TxIntent
deriving instance DecidableEq for Checked

end Checker.Transaction

end
