module

public import CODE.Checker.Entry
public import PROOF.Checker.FrameLemmas
public import PROOF.Checker.TypesLemmas
public import PROOF.Checker.RlpLemmas
import PROOF.Checker.Lemmas
import PROOF.Checker.TransactionLemmas

public section

namespace Checker

/-! ## Flags -/

/-- A flag as a field: one byte, 1 for true and 0 for false. -/
@[expose] def flagField (b : Bool) : List UInt8 :=
  [if b then 1 else 0]

theorem flag_flagField (b : Bool) : flag (flagField b) = some b := by
  cases b <;> rfl

/-- Only the field of a flag is read as that flag. -/
theorem flagField_of_flag {f : List UInt8} {b : Bool} (h : flag f = some b) : f = flagField b := by
  unfold flag at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h

/-! ## Names are short -/

theorem PackageKind.name_length_lt (x : PackageKind) : x.name.length < 2 ^ 32 := by
  cases x <;> decide

theorem InputKind.name_length_lt (x : InputKind) : x.name.length < 2 ^ 32 := by
  cases x <;> decide

theorem ChainStatus.name_length_lt (x : ChainStatus) : x.name.length < 2 ^ 32 := by
  cases x <;> decide

theorem Finality.name_length_lt (x : Finality) : x.name.length < 2 ^ 32 := by
  cases x <;> decide

theorem flagField_length_lt (b : Bool) : (flagField b).length < 2 ^ 32 := by
  cases b <;> decide

/-! ## The first two fields of selector 7 -/

theorem documentOf_none : documentOf [] [] = some none := rfl

theorem documentOf_some (k : InputKind) (m : Bool) :
    documentOf k.name (flagField m) = some (some { inputKind := k, digestMatches := m }) := by
  cases k <;> cases m <;> rfl

/-- What `documentOf` accepts: two empty fields, or a name and a flag. -/
theorem fields_of_documentOf {kind digestMatches : List UInt8} {doc : Option DocumentResult}
    (h : documentOf kind digestMatches = some doc) :
    (kind = [] ∧ digestMatches = [] ∧ doc = none) ∨
    (∃ k m, kind = InputKind.name k ∧ digestMatches = flagField m ∧
      doc = some { inputKind := k, digestMatches := m }) := by
  unfold documentOf at h
  split at h
  · cases h; exact Or.inl ⟨rfl, rfl, rfl⟩
  · cases h
  · split at h
    · next k m hk hm =>
      cases h
      exact Or.inr ⟨k, m, (InputKind.name_of_parse hk).symm, flagField_of_flag hm, rfl⟩
    · cases h

/-! ## call -/

theorem call_of_long (input : ByteArray) (h : maxInput < input.size) :
    (call input).data.toList = [1] := by
  simp [call, Nat.not_le.mpr h]

theorem call_of_not_long (input : ByteArray) (h : input.size ≤ maxInput) :
    (call input).data.toList = dispatch input.data.toList := by
  simp [call, h]

/-! ## dispatch: the fields are parsed once, then the selector and the fields decide -/

theorem dispatch_of_unframe {selector : UInt8} {rest : List UInt8} {fields : List (List UInt8)}
    (h : unframe rest = some fields) : dispatch (selector :: rest) = answer selector fields := by
  simp [dispatch, h]

theorem dispatch_frame (selector : UInt8) (fields : List (List UInt8))
    (h : ∀ f ∈ fields, f.length < 2 ^ 32) :
    dispatch (selector :: frame fields) = answer selector fields :=
  dispatch_of_unframe (unframe_frame fields h)

/-- An answer other than `[1]` comes from a selector and fields that parse. -/
theorem answer_of_dispatch_ne {input : List UInt8} (h : dispatch input ≠ [1]) :
    ∃ selector fields, input = selector :: frame fields ∧ (∀ f ∈ fields, f.length < 2 ^ 32) ∧
      answer selector fields ≠ [1] := by
  unfold dispatch at h
  split at h
  · exact absurd rfl h
  · next selector rest =>
    split at h
    · next fields hfields =>
      exact ⟨selector, fields, by rw [frame_of_unframe rest fields hfields],
        length_lt_of_unframe rest fields hfields, h⟩
    · exact absurd rfl h

/-! ## The writer of the fields (selectors 10 and 11) -/

theorem lengthBytes_eq (n : Nat) : lengthBytes n = bytesOfNat 4 n := by
  rw [bytesOfNat_four]
  simp [lengthBytes]

theorem writeFieldsLoop_eq (fs pieces : List (List UInt8)) :
    writeFieldsLoop fs pieces = pieces.reverse.flatten ++ frame fs := by
  induction fs generalizing pieces with
  | nil => simp [writeFieldsLoop, joinPieces_eq, frame_nil]
  | cons f fs ih => rw [writeFieldsLoop, ih, frame_cons, lengthBytes_eq]; simp

/-- What the module writes as a result of fields is `frame` of those fields. -/
theorem writeFields_eq (fields : List (List UInt8)) : writeFields fields = frame fields := by
  simp [writeFields, writeFieldsLoop_eq]

/-! ## The item that selector 10 encodes -/

theorem accessListItem_depth (al : List Transaction.AccessEntry) :
    (Transaction.accessListItem al).depth ≤ 3 := by
  have hkeys (ks : List (List UInt8)) : Rlp.Item.depthList (ks.map Rlp.Item.bytes) = 0 := by
    induction ks with
    | nil => simp [Rlp.Item.depthList]
    | cons k ks ih => simp [Rlp.Item.depthList, Rlp.depth_bytes, ih]
  rw [Transaction.accessListItem_eq, Rlp.depth_list]
  have : Rlp.Item.depthList (al.map (fun e =>
      Rlp.Item.list [.bytes e.address, .list (e.storageKeys.map Rlp.Item.bytes)])) ≤ 2 := by
    rw [Rlp.depthList_le_iff]
    intro i hi
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hi
    simp [Rlp.depth_list, Rlp.depth_bytes, Rlp.Item.depthList, hkeys]
  omega

/-! ## Selectors 9 and 11: their helpers -/

/-- The coordinates that `Curve.toAffine p` returns are below `p`. -/
theorem toAffine_lt {p : Nat} (hp : 0 < p) {P : Curve.JPoint} {x y : Nat}
    (h : Curve.toAffine p P = some (x, y)) : x < p ∧ y < p := by
  unfold Curve.toAffine at h
  split at h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Nat.mod_lt _ hp, Nat.mod_lt _ hp⟩

/-- The coordinates that `Secp256k1.recover` returns are below `p`: 32 bytes hold each. -/
theorem recover_lt_p {r s v z qx qy : Nat} (h : Secp256k1.recover r s v z = some (qx, qy)) :
    qx < Secp256k1.p ∧ qy < Secp256k1.p := by
  unfold Secp256k1.recover at h
  split at h
  · split at h
    · cases h
    · exact toAffine_lt (by decide) h
  · cases h

/-- What `answerRecover` accepts: three fields of 32 bytes and one byte. -/
theorem fields_of_answerRecover {r s z v : List UInt8} (h : answerRecover r s z v ≠ [1]) :
    ∃ vb, v = [vb] ∧ r.length = 32 ∧ s.length = 32 ∧ z.length = 32 := by
  unfold answerRecover at h
  split at h
  · next vb =>
    split at h
    · next hl => exact ⟨vb, rfl, hl.1, hl.2.1, hl.2.2⟩
    · exact absurd rfl h
  · exact absurd rfl h

theorem expectedOf_true (e : List UInt8) : expectedOf true e = some (some e) := rfl

theorem expectedOf_false_nil : expectedOf false [] = some none := rfl

/-- What `answerCheck` accepts: a number, a sender of 20 bytes, and the flag true, or the flag
false with an empty last field. -/
theorem fields_of_answerCheck {raw ch snd fl ex : List UInt8}
    (h : answerCheck raw ch snd fl ex ≠ [1]) :
    ∃ c, ch = Rlp.natBytes c ∧ snd.length = 20 ∧
      (fl = flagField true ∨ (fl = flagField false ∧ ex = [])) := by
  unfold answerCheck at h
  split at h
  · next c b hc hb =>
    split at h
    · next hsnd =>
      split at h
      · exact absurd rfl h
      · next e he =>
        refine ⟨c, (Rlp.natOf_eq_some_iff ch c).mp hc, hsnd, ?_⟩
        rw [flagField_of_flag hb]
        cases b with
        | true => exact Or.inl rfl
        | false =>
          refine Or.inr ⟨rfl, ?_⟩
          cases ex with
          | nil => rfl
          | cons x xs => simp [expectedOf] at he
    · exact absurd rfl h
  · exact absurd rfl h

/-- Selector 11 on a number, a sender of 20 bytes, a flag and a last field that go together:
the answer that `Transaction.check` decides. -/
theorem answerCheck_of (raw : List UInt8) (c : Nat) (snd : List UInt8) (b : Bool)
    (ex : List UInt8) (e : Option (List UInt8)) (hsnd : snd.length = 20)
    (he : expectedOf b ex = some e) :
    answerCheck raw (Rlp.natBytes c) snd (flagField b) ex =
      match Transaction.check raw c snd e with
      | .ok t =>
        0 :: frame [t.hash, Rlp.natBytes t.intent.chainId, t.intent.sender,
          Rlp.natBytes t.intent.nonce, Rlp.natBytes t.intent.gasLimit,
          Rlp.natBytes t.intent.maxFeePerGas, Rlp.natBytes t.intent.maxPriorityFeePerGas,
          t.intent.data]
      | .error (.reason r) => 2 :: r.name
      | .error .noReason => [1] := by
  have hc : Rlp.natOf (Rlp.natBytes c) = some c := (Rlp.natOf_eq_some_iff _ c).mpr rfl
  simp only [answerCheck, hc, flag_flagField, hsnd, he, writeFields_eq, ite_true]
  cases Transaction.check raw c snd e with
  | ok t => rfl
  | error r => cases r <;> rfl

/-! ## answer, selector by selector -/

/-- The fields for which `answer` is not `[1]`. -/
theorem wellFormed_of_answer_ne {selector : UInt8} {fields : List (List UInt8)}
    (h : answer selector fields ≠ [1]) :
    (selector = 1 ∧ ∃ c, fields = [c]) ∨
    (selector = 2 ∧ ∃ data, fields = [data]) ∨
    (selector = 3 ∧ ∃ b e m, fields = [b, e, m] ∧ b.length = 32 ∧ e.length = 32 ∧
      m.length = 32 ∧ natOfBytes m ≠ 0) ∨
    (selector = 4 ∧ ∃ d o, fields = [d, o]) ∨
    (selector = 5 ∧ ∃ m, fields = [m]) ∨
    (selector = 6 ∧ ∃ k t i f,
      fields = [PackageKind.name k, flagField t, flagField i, flagField f]) ∨
    (selector = 7 ∧ ∃ cm s fin er, fields = [[], [], flagField cm, ChainStatus.name s,
      Finality.name fin, flagField er]) ∨
    (selector = 7 ∧ ∃ k dm cm s fin er, fields = [InputKind.name k, flagField dm, flagField cm,
      ChainStatus.name s, Finality.name fin, flagField er]) ∨
    (selector = 8 ∧ ∃ m, fields = [m]) ∨
    (selector = 9 ∧ ∃ r s z v, fields = [r, s, z, [v]] ∧ r.length = 32 ∧ s.length = 32 ∧
      z.length = 32) ∨
    (selector = 10 ∧ ∃ raw, fields = [raw]) ∨
    (selector = 11 ∧ ∃ raw c snd e, fields = [raw, Rlp.natBytes c, snd, flagField true, e] ∧
      snd.length = 20) ∨
    (selector = 11 ∧ ∃ raw c snd, fields = [raw, Rlp.natBytes c, snd, flagField false, []] ∧
      snd.length = 20) ∨
    (selector = 12 ∧ ∃ data, fields = [data]) ∨
    (selector = 13 ∧ (Replay.scriptOf fields).isSome) := by
  unfold answer at h
  split at h
  · exact Or.inl ⟨rfl, _, rfl⟩
  · right
    left
    exact ⟨rfl, _, rfl⟩
  · next b e m =>
    split at h
    · next hl =>
      split at h
      · exact absurd rfl h
      · next hm =>
        iterate 2 right
        left
        exact ⟨rfl, b, e, m, rfl, hl.1, hl.2.1, hl.2.2, hm⟩
    · exact absurd rfl h
  · iterate 3 right
    left
    exact ⟨rfl, _, _, rfl⟩
  · iterate 4 right
    left
    exact ⟨rfl, _, rfl⟩
  · split at h
    · next k t i f hk ht hi hf =>
      iterate 5 right
      left
      refine ⟨rfl, k, t, i, f, ?_⟩
      rw [← PackageKind.name_of_parse hk, flagField_of_flag ht, flagField_of_flag hi,
        flagField_of_flag hf]
    · exact absurd rfl h
  · split at h
    · next doc cm s fin er hdoc hcm hs hfin her =>
      rcases fields_of_documentOf hdoc with ⟨rfl, rfl, rfl⟩ | ⟨k, dm, rfl, rfl, rfl⟩
      · iterate 6 right
        left
        refine ⟨rfl, cm, s, fin, er, ?_⟩
        rw [← ChainStatus.name_of_parse hs, ← Finality.name_of_parse hfin, flagField_of_flag hcm,
          flagField_of_flag her]
      · iterate 7 right
        left
        refine ⟨rfl, k, dm, cm, s, fin, er, ?_⟩
        rw [← ChainStatus.name_of_parse hs, ← Finality.name_of_parse hfin, flagField_of_flag hcm,
          flagField_of_flag her]
    · exact absurd rfl h
  · iterate 8 right
    left
    exact ⟨rfl, _, rfl⟩
  · next r s z v =>
    obtain ⟨vb, rfl, hr, hs, hz⟩ := fields_of_answerRecover h
    iterate 9 right
    left
    exact ⟨rfl, r, s, z, vb, rfl, hr, hs, hz⟩
  · iterate 10 right
    left
    exact ⟨rfl, _, rfl⟩
  · next raw ch snd fl ex =>
    obtain ⟨c, rfl, hsnd, hfl | ⟨hfl, rfl⟩⟩ := fields_of_answerCheck h
    · subst hfl
      iterate 11 right
      left
      exact ⟨rfl, raw, c, snd, ex, rfl, hsnd⟩
    · subst hfl
      iterate 12 right
      left
      exact ⟨rfl, raw, c, snd, rfl, hsnd⟩
  · iterate 13 right
    left
    exact ⟨rfl, _, rfl⟩
  · iterate 14 right
    refine ⟨rfl, ?_⟩
    unfold Replay.answer at h
    split at h
    · next sc hsc => rw [hsc]; rfl
    · exact absurd rfl h
  · exact absurd rfl h

/-! ## dispatch, selector by selector: every well-formed call -/

theorem dispatch_payload (c : List UInt8) (hc : c.length < 2 ^ 32) :
    (∀ p, payload c = .ok p → dispatch (1 :: frame [c]) = 0 :: p) ∧
    (∀ r, payload c = .error r → dispatch (1 :: frame [c]) = 2 :: r.name) := by
  have h : dispatch (1 :: frame [c]) = reply (payload c) :=
    dispatch_frame 1 [c] (by simpa using hc)
  exact ⟨fun p hp => by rw [h, hp]; rfl, fun r hr => by rw [h, hr]; rfl⟩

theorem dispatch_parsePayload (data : List UInt8) (hdata : data.length < 2 ^ 32) :
    (∀ c, parsePayload data = .ok c → dispatch (2 :: frame [data]) = 0 :: c) ∧
    (∀ r, parsePayload data = .error r → dispatch (2 :: frame [data]) = 2 :: r.name) := by
  have h : dispatch (2 :: frame [data]) = reply (parsePayload data) :=
    dispatch_frame 2 [data] (by simpa using hdata)
  exact ⟨fun c hc => by rw [h, hc]; rfl, fun r hr => by rw [h, hr]; rfl⟩

theorem dispatch_modPow (b e m : List UInt8) (hb : b.length = 32) (he : e.length = 32)
    (hm : m.length = 32) (h0 : natOfBytes m ≠ 0) :
    dispatch (3 :: frame [b, e, m]) =
      0 :: bytesOfNat 32 (modPow (natOfBytes b) (natOfBytes e) (natOfBytes m)) := by
  rw [dispatch_frame 3 [b, e, m] (by simp [hb, he, hm])]
  simp [answer, hb, he, hm, h0]

/-- The 32 bytes of selector 3's answer, read as a number, are the power reduced modulo the
modulus: 32 bytes hold it, because it is below the modulus and the modulus is below 256^32. -/
theorem dispatch_modPow_value (b e m : List UInt8) (hb : b.length = 32) (he : e.length = 32)
    (hm : m.length = 32) (h0 : natOfBytes m ≠ 0) :
    ∃ r, dispatch (3 :: frame [b, e, m]) = 0 :: r ∧ r.length = 32 ∧
      natOfBytes r = natOfBytes b ^ natOfBytes e % natOfBytes m := by
  refine ⟨_, dispatch_modPow b e m hb he hm h0, bytesOfNat_length 32 _, ?_⟩
  have h1 : natOfBytes b ^ natOfBytes e % natOfBytes m < natOfBytes m :=
    Nat.mod_lt _ (Nat.pos_of_ne_zero h0)
  have h2 := natOfBytes_lt m
  rw [hm] at h2
  rw [natOfBytes_bytesOfNat, modPow_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_trans h1 h2)

theorem dispatch_commitment (d o : List UInt8) (hd : d.length < 2 ^ 32) (ho : o.length < 2 ^ 32) :
    (∀ c, commitment d o = .ok c → dispatch (4 :: frame [d, o]) = 0 :: c) ∧
    (∀ r, commitment d o = .error r → dispatch (4 :: frame [d, o]) = 2 :: r.name) := by
  have h : dispatch (4 :: frame [d, o]) = reply (commitment d o) :=
    dispatch_frame 4 [d, o] (by simp [hd, ho])
  exact ⟨fun c hc => by rw [h, hc]; rfl, fun r hr => by rw [h, hr]; rfl⟩

theorem dispatch_sha256 (m : List UInt8) (hm : m.length < 2 ^ 32) :
    dispatch (5 :: frame [m]) = 0 :: sha256 m :=
  dispatch_frame 5 [m] (by simpa using hm)

theorem dispatch_kindMatchesContent (k : PackageKind) (t i f : Bool) :
    dispatch (6 :: frame [k.name, flagField t, flagField i, flagField f]) =
      0 :: flagField (kindMatchesContent k t i f) := by
  rw [dispatch_frame 6 _ (by simpa using ⟨PackageKind.name_length_lt k, flagField_length_lt t,
    flagField_length_lt i, flagField_length_lt f⟩)]
  simp only [answer, PackageKind.parse_name, flag_flagField]
  rfl

theorem dispatch_outcome_noDocument (cm : Bool) (s : ChainStatus) (fin : Finality) (er : Bool) :
    dispatch (7 :: frame [[], [], flagField cm, s.name, fin.name, flagField er]) =
      0 :: (outcome { document := none, commitment := { matched := cm },
                      chain := { status := s, finality := fin }, evidenceReady := er }).name := by
  rw [dispatch_frame 7 _ (by simpa using ⟨flagField_length_lt cm, ChainStatus.name_length_lt s,
    Finality.name_length_lt fin, flagField_length_lt er⟩)]
  simp only [answer, documentOf_none, ChainStatus.parse_name, Finality.parse_name, flag_flagField]

theorem dispatch_outcome_document (k : InputKind) (dm cm : Bool) (s : ChainStatus) (fin : Finality)
    (er : Bool) :
    dispatch (7 :: frame [k.name, flagField dm, flagField cm, s.name, fin.name, flagField er]) =
      0 :: (outcome { document := some { inputKind := k, digestMatches := dm },
                      commitment := { matched := cm }, chain := { status := s, finality := fin },
                      evidenceReady := er }).name := by
  rw [dispatch_frame 7 _ (by simpa using ⟨InputKind.name_length_lt k, flagField_length_lt dm,
    flagField_length_lt cm, ChainStatus.name_length_lt s, Finality.name_length_lt fin,
    flagField_length_lt er⟩)]
  simp only [answer, documentOf_some, ChainStatus.parse_name, Finality.parse_name, flag_flagField]

theorem dispatch_keccak256 (m : List UInt8) (hm : m.length < 2 ^ 32) :
    dispatch (8 :: frame [m]) = 0 :: Keccak.keccak256 m :=
  dispatch_frame 8 [m] (by simpa using hm)

theorem dispatch_recover (r s z : List UInt8) (v : UInt8) (hr : r.length = 32)
    (hs : s.length = 32) (hz : z.length = 32) :
    (Secp256k1.recover (natOfBytes r) (natOfBytes s) v.toNat (natOfBytes z) = none →
      dispatch (9 :: frame [r, s, z, [v]]) = [0]) ∧
    (∀ qx qy, Secp256k1.recover (natOfBytes r) (natOfBytes s) v.toNat (natOfBytes z) =
        some (qx, qy) →
      dispatch (9 :: frame [r, s, z, [v]]) =
        0 :: (bytesOfNat 32 qx ++ bytesOfNat 32 qy ++ Secp256k1.address qx qy)) := by
  have h : dispatch (9 :: frame [r, s, z, [v]]) = answerRecover r s z [v] :=
    dispatch_frame 9 _ (by simp [hr, hs, hz])
  refine ⟨fun hn => ?_, fun qx qy hq => ?_⟩
  · rw [h]
    simp [answerRecover, hr, hs, hz, hn]
  · rw [h]
    simp [answerRecover, hr, hs, hz, hq]

theorem dispatch_decode (raw : List UInt8) (hraw : raw.length < 2 ^ 32) :
    (∀ f a, Transaction.decodeTx raw = .ok (f, a) →
      dispatch (10 :: frame [raw]) =
        0 :: frame [Rlp.natBytes f.chainId, Rlp.natBytes f.nonce,
          Rlp.natBytes f.maxPriorityFeePerGas, Rlp.natBytes f.maxFeePerGas, Rlp.natBytes f.gas,
          f.to, Rlp.natBytes f.value, f.data, Rlp.encode (Transaction.accessListItem f.accessList),
          Rlp.natBytes f.v, Rlp.natBytes f.r, Rlp.natBytes f.s, a]) ∧
    (∀ r, Transaction.decodeTx raw = .error r → dispatch (10 :: frame [raw]) = 2 :: r.name) := by
  have h : dispatch (10 :: frame [raw]) = answerDecode raw :=
    dispatch_frame 10 [raw] (by simpa using hraw)
  refine ⟨fun f a hd => ?_, fun r hd => ?_⟩
  · rw [h, answerDecode, hd]
    exact congrArg (List.cons 0) (writeFields_eq _)
  · rw [h, answerDecode, hd]

theorem dispatch_check_expected (raw : List UInt8) (c : Nat) (snd e : List UInt8)
    (hraw : raw.length < 2 ^ 32) (hc : (Rlp.natBytes c).length < 2 ^ 32) (hsnd : snd.length = 20)
    (he : e.length < 2 ^ 32) :
    (∀ t, Transaction.check raw c snd (some e) = .ok t →
      dispatch (11 :: frame [raw, Rlp.natBytes c, snd, flagField true, e]) =
        0 :: frame [t.hash, Rlp.natBytes t.intent.chainId, t.intent.sender,
          Rlp.natBytes t.intent.nonce, Rlp.natBytes t.intent.gasLimit,
          Rlp.natBytes t.intent.maxFeePerGas, Rlp.natBytes t.intent.maxPriorityFeePerGas,
          t.intent.data]) ∧
    (∀ r, Transaction.check raw c snd (some e) = .error (.reason r) →
      dispatch (11 :: frame [raw, Rlp.natBytes c, snd, flagField true, e]) = 2 :: r.name) ∧
    (Transaction.check raw c snd (some e) = .error .noReason →
      dispatch (11 :: frame [raw, Rlp.natBytes c, snd, flagField true, e]) = [1]) := by
  have h : dispatch (11 :: frame [raw, Rlp.natBytes c, snd, flagField true, e]) =
      answerCheck raw (Rlp.natBytes c) snd (flagField true) e :=
    dispatch_frame 11 _ (by simp [hraw, hc, hsnd, he, flagField])
  rw [h, answerCheck_of raw c snd true e (some e) hsnd (expectedOf_true e)]
  exact ⟨fun t ht => by rw [ht], fun r hr => by rw [hr], fun hn => by rw [hn]⟩

theorem dispatch_check_noExpected (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (hraw : raw.length < 2 ^ 32) (hc : (Rlp.natBytes c).length < 2 ^ 32)
    (hsnd : snd.length = 20) :
    (∀ t, Transaction.check raw c snd none = .ok t →
      dispatch (11 :: frame [raw, Rlp.natBytes c, snd, flagField false, []]) =
        0 :: frame [t.hash, Rlp.natBytes t.intent.chainId, t.intent.sender,
          Rlp.natBytes t.intent.nonce, Rlp.natBytes t.intent.gasLimit,
          Rlp.natBytes t.intent.maxFeePerGas, Rlp.natBytes t.intent.maxPriorityFeePerGas,
          t.intent.data]) ∧
    (∀ r, Transaction.check raw c snd none = .error (.reason r) →
      dispatch (11 :: frame [raw, Rlp.natBytes c, snd, flagField false, []]) = 2 :: r.name) ∧
    (Transaction.check raw c snd none = .error .noReason →
      dispatch (11 :: frame [raw, Rlp.natBytes c, snd, flagField false, []]) = [1]) := by
  have h : dispatch (11 :: frame [raw, Rlp.natBytes c, snd, flagField false, []]) =
      answerCheck raw (Rlp.natBytes c) snd (flagField false) [] :=
    dispatch_frame 11 _ (by simp [hraw, hc, hsnd, flagField])
  rw [h, answerCheck_of raw c snd false [] none hsnd expectedOf_false_nil]
  exact ⟨fun t ht => by rw [ht], fun r hr => by rw [hr], fun hn => by rw [hn]⟩

theorem dispatch_calldataGas (data : List UInt8) (hdata : data.length < 2 ^ 32) :
    dispatch (12 :: frame [data]) = 0 :: bytesOfNat 8 (Transaction.calldataGas data) ∧
      Transaction.calldataGas data < 2 ^ 64 := by
  refine ⟨dispatch_frame 12 [data] (by simpa using hdata), ?_⟩
  rw [Transaction.calldataGas_eq]
  have := List.count_le_length (a := (0 : UInt8)) (l := data)
  omega

/-- Selector 13 is `Replay.answer`: the tests' replay of a whole run. -/
theorem dispatch_replay (fields : List (List UInt8)) (h : ∀ f ∈ fields, f.length < 2 ^ 32) :
    dispatch (13 :: frame fields) = Replay.answer fields :=
  dispatch_frame 13 fields h

/-! ## dispatch: everything else is answered `[1]` -/

/-- An answer other than `[1]` is given only to a well-formed call of one of the thirteen
selectors. -/
theorem wellFormed_of_dispatch_ne (input : List UInt8) (h : dispatch input ≠ [1]) :
    (∃ c, c.length < 2 ^ 32 ∧ input = 1 :: frame [c]) ∨
    (∃ data, data.length < 2 ^ 32 ∧ input = 2 :: frame [data]) ∨
    (∃ b e m, b.length = 32 ∧ e.length = 32 ∧ m.length = 32 ∧ natOfBytes m ≠ 0 ∧
      input = 3 :: frame [b, e, m]) ∨
    (∃ d o, d.length < 2 ^ 32 ∧ o.length < 2 ^ 32 ∧ input = 4 :: frame [d, o]) ∨
    (∃ m, m.length < 2 ^ 32 ∧ input = 5 :: frame [m]) ∨
    (∃ k t i f, input = 6 :: frame [PackageKind.name k, flagField t, flagField i, flagField f]) ∨
    (∃ cm s fin er, input = 7 :: frame [[], [], flagField cm, ChainStatus.name s,
      Finality.name fin, flagField er]) ∨
    (∃ k dm cm s fin er, input = 7 :: frame [InputKind.name k, flagField dm, flagField cm,
      ChainStatus.name s, Finality.name fin, flagField er]) ∨
    (∃ m, m.length < 2 ^ 32 ∧ input = 8 :: frame [m]) ∨
    (∃ r s z v, r.length = 32 ∧ s.length = 32 ∧ z.length = 32 ∧
      input = 9 :: frame [r, s, z, [v]]) ∨
    (∃ raw, raw.length < 2 ^ 32 ∧ input = 10 :: frame [raw]) ∨
    (∃ raw c snd e, raw.length < 2 ^ 32 ∧ (Rlp.natBytes c).length < 2 ^ 32 ∧ snd.length = 20 ∧
      e.length < 2 ^ 32 ∧ input = 11 :: frame [raw, Rlp.natBytes c, snd, flagField true, e]) ∨
    (∃ raw c snd, raw.length < 2 ^ 32 ∧ (Rlp.natBytes c).length < 2 ^ 32 ∧ snd.length = 20 ∧
      input = 11 :: frame [raw, Rlp.natBytes c, snd, flagField false, []]) ∨
    (∃ data, data.length < 2 ^ 32 ∧ input = 12 :: frame [data]) ∨
    (∃ fields, (∀ f ∈ fields, f.length < 2 ^ 32) ∧ (Replay.scriptOf fields).isSome ∧
      input = 13 :: frame fields) := by
  obtain ⟨selector, fields, rfl, hlt, hne⟩ := answer_of_dispatch_ne h
  rcases wellFormed_of_answer_ne hne with ⟨rfl, c, rfl⟩ | ⟨rfl, data, rfl⟩ |
    ⟨rfl, b, e, m, rfl, hb, he, hm, h0⟩ | ⟨rfl, d, o, rfl⟩ | ⟨rfl, m, rfl⟩ |
    ⟨rfl, k, t, i, f, rfl⟩ | ⟨rfl, cm, s, fin, er, rfl⟩ | ⟨rfl, k, dm, cm, s, fin, er, rfl⟩ |
    ⟨rfl, m, rfl⟩ | ⟨rfl, r, s, z, v, rfl, hr, hs, hz⟩ | ⟨rfl, raw, rfl⟩ |
    ⟨rfl, raw, c, snd, e, rfl, hsnd⟩ | ⟨rfl, raw, c, snd, rfl, hsnd⟩ | ⟨rfl, data, rfl⟩ |
    ⟨rfl, hs⟩
  · exact Or.inl ⟨c, hlt c (by simp), rfl⟩
  · right
    left
    exact ⟨data, hlt data (by simp), rfl⟩
  · iterate 2 right
    left
    exact ⟨b, e, m, hb, he, hm, h0, rfl⟩
  · iterate 3 right
    left
    exact ⟨d, o, hlt d (by simp), hlt o (by simp), rfl⟩
  · iterate 4 right
    left
    exact ⟨m, hlt m (by simp), rfl⟩
  · iterate 5 right
    left
    exact ⟨k, t, i, f, rfl⟩
  · iterate 6 right
    left
    exact ⟨cm, s, fin, er, rfl⟩
  · iterate 7 right
    left
    exact ⟨k, dm, cm, s, fin, er, rfl⟩
  · iterate 8 right
    left
    exact ⟨m, hlt m (by simp), rfl⟩
  · iterate 9 right
    left
    exact ⟨r, s, z, v, hr, hs, hz, rfl⟩
  · iterate 10 right
    left
    exact ⟨raw, hlt raw (by simp), rfl⟩
  · iterate 11 right
    left
    exact ⟨raw, c, snd, e, hlt raw (by simp), hlt _ (by simp), hsnd, hlt e (by simp), rfl⟩
  · iterate 12 right
    left
    exact ⟨raw, c, snd, hlt raw (by simp), hlt _ (by simp), hsnd, rfl⟩
  · iterate 13 right
    left
    exact ⟨data, hlt data (by simp), rfl⟩
  · iterate 14 right
    exact ⟨fields, hlt, hs, rfl⟩

/-! ## dispatch: the three statuses -/

theorem reply_status (r : Except EvidenceReason (List UInt8)) :
    (∃ result, reply r = 0 :: result) ∨ (∃ reason : EvidenceReason, reply r = 2 :: reason.name) := by
  cases r with
  | ok result => exact Or.inl ⟨result, rfl⟩
  | error reason => exact Or.inr ⟨reason, rfl⟩

theorem status_of_reply (r : Except EvidenceReason (List UInt8)) :
    reply r = [1] ∨ (∃ result, reply r = 0 :: result) ∨
      (∃ reason : EvidenceReason, reply r = 2 :: reason.name) ∨
      (∃ reason : TxReason, reply r = 2 :: reason.name) := by
  rcases reply_status r with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem status_of_answerRecover (r s z v : List UInt8) :
    answerRecover r s z v = [1] ∨ (∃ result, answerRecover r s z v = 0 :: result) ∨
      (∃ reason : EvidenceReason, answerRecover r s z v = 2 :: reason.name) ∨
      (∃ reason : TxReason, answerRecover r s z v = 2 :: reason.name) := by
  unfold answerRecover
  split
  · split
    · split
      · exact Or.inr (Or.inl ⟨_, rfl⟩)
      · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem status_of_answerDecode (raw : List UInt8) :
    answerDecode raw = [1] ∨ (∃ result, answerDecode raw = 0 :: result) ∨
      (∃ reason : EvidenceReason, answerDecode raw = 2 :: reason.name) ∨
      (∃ reason : TxReason, answerDecode raw = 2 :: reason.name) := by
  unfold answerDecode
  split
  · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
  · exact Or.inr (Or.inl ⟨_, rfl⟩)

theorem status_of_answerCheck (raw ch snd fl ex : List UInt8) :
    answerCheck raw ch snd fl ex = [1] ∨ (∃ result, answerCheck raw ch snd fl ex = 0 :: result) ∨
      (∃ reason : EvidenceReason, answerCheck raw ch snd fl ex = 2 :: reason.name) ∨
      (∃ reason : TxReason, answerCheck raw ch snd fl ex = 2 :: reason.name) := by
  unfold answerCheck
  split
  · split
    · split
      · exact Or.inl rfl
      · split
        · exact Or.inr (Or.inl ⟨_, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
        · exact Or.inl rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

theorem answer_status (selector : UInt8) (fields : List (List UInt8)) :
    answer selector fields = [1] ∨ (∃ result, answer selector fields = 0 :: result) ∨
      (∃ reason : EvidenceReason, answer selector fields = 2 :: reason.name) ∨
      (∃ reason : TxReason, answer selector fields = 2 :: reason.name) := by
  unfold answer
  split
  · exact status_of_reply _
  · exact status_of_reply _
  · split
    · split
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inl rfl
  · exact status_of_reply _
  · exact Or.inr (Or.inl ⟨_, rfl⟩)
  · split
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨_, rfl⟩)
  · exact status_of_answerRecover _ _ _ _
  · exact status_of_answerDecode _
  · exact status_of_answerCheck _ _ _ _ _
  · exact Or.inr (Or.inl ⟨_, rfl⟩)
  · unfold Replay.answer
    split
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- Every answer is `[1]`, or 0 and a result, or 2 and the name of a reason: an
`EvidenceReason` or a `TxReason`. -/
theorem dispatch_status (input : List UInt8) :
    dispatch input = [1] ∨ (∃ result, dispatch input = 0 :: result) ∨
      (∃ reason : EvidenceReason, dispatch input = 2 :: reason.name) ∨
      (∃ reason : TxReason, dispatch input = 2 :: reason.name) := by
  unfold dispatch
  split
  · exact Or.inl rfl
  · split
    · exact answer_status _ _
    · exact Or.inl rfl

end Checker
