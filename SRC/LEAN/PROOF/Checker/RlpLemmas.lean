module

public import CODE.Checker.Arith
public import CODE.Checker.Rlp
import PROOF.Checker.Lemmas

public section

namespace Checker.Rlp

/-! ## What the statements say: depth and lengths -/

mutual

/-- How deep lists are nested in an item: 0 for a string, one more than its deepest item for a
list (so 1 for the empty list). -/
@[expose] def Item.depth : Item → Nat
  | .bytes _ => 0
  | .list items => Item.depthList items + 1

/-- The depth of the deepest item of a row of items, 0 for no item. -/
@[expose] def Item.depthList : List Item → Nat
  | [] => 0
  | i :: is => max i.depth (Item.depthList is)

end

mutual

/-- Every length that the encoding of the item writes into a header is below 2^64: the length
of each string, and the length of the payload of each list (the encodings of its items, one
after another). Longer items have no encoding: a length takes at most 8 bytes. -/
@[expose] def Item.LengthsFit : Item → Prop
  | .bytes s => s.length < 2 ^ 64
  | .list items => ((items.map encode).flatten).length < 2 ^ 64 ∧ Item.ListFits items

/-- `Item.LengthsFit` for every item of a row. -/
@[expose] def Item.ListFits : List Item → Prop
  | [] => True
  | i :: is => i.LengthsFit ∧ Item.ListFits is

end

theorem depth_bytes (s : List UInt8) : (Item.bytes s).depth = 0 := by
  simp [Item.depth]

theorem depth_list (items : List Item) : (Item.list items).depth = Item.depthList items + 1 := by
  simp [Item.depth]

theorem depthList_le_iff (items : List Item) (d : Nat) :
    Item.depthList items ≤ d ↔ ∀ i ∈ items, i.depth ≤ d := by
  induction items with
  | nil => simp [Item.depthList]
  | cons i is ih => simp [Item.depthList, Nat.max_le, ih]

theorem lengthsFit_bytes (s : List UInt8) : (Item.bytes s).LengthsFit ↔ s.length < 2 ^ 64 := by
  simp [Item.LengthsFit]

theorem lengthsFit_list (items : List Item) :
    (Item.list items).LengthsFit ↔
      ((items.map encode).flatten).length < 2 ^ 64 ∧ Item.ListFits items := by
  simp [Item.LengthsFit]

theorem listFits_iff (items : List Item) : Item.ListFits items ↔ ∀ i ∈ items, i.LengthsFit := by
  induction items with
  | nil => simp [Item.ListFits]
  | cons i is ih => simp [Item.ListFits, ih]

/-! ## Integers: `natBytes` and `natOf` -/

theorem natBytesLoop_acc (fuel n : Nat) (acc : List UInt8) :
    natBytesLoop fuel n acc = natBytesLoop fuel n [] ++ acc := by
  induction fuel generalizing n acc with
  | zero => simp [natBytesLoop]
  | succ fuel ih =>
    simp only [natBytesLoop]
    split
    · simp
    · rw [ih _ (UInt8.ofNat n :: acc), ih _ [UInt8.ofNat n]]
      simp

/-- Any fuel of at least `n` gives the same bytes. -/
theorem natBytesLoop_fuel (f g n : Nat) (acc : List UInt8) (hf : n ≤ f) (hg : n ≤ g) :
    natBytesLoop f n acc = natBytesLoop g n acc := by
  induction f generalizing g n acc with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    cases g <;> simp [natBytesLoop]
  | succ f ih =>
    cases g with
    | zero =>
      have hn : n = 0 := by omega
      subst hn
      simp [natBytesLoop]
    | succ g =>
      simp only [natBytesLoop]
      split
      · rfl
      · exact ih g (n / 256) _ (by omega) (by omega)

theorem natBytes_zero : natBytes 0 = [] := rfl

/-- A number above 0: the bytes of `n / 256`, then its lowest byte. -/
theorem natBytes_of_pos (n : Nat) (h : 0 < n) :
    natBytes n = natBytes (n / 256) ++ [UInt8.ofNat n] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold natBytes
  rw [natBytesLoop, ite_eq_right (by omega), natBytesLoop_acc,
    natBytesLoop_fuel m ((m + 1) / 256) ((m + 1) / 256) [] (by omega) (by omega)]

theorem natOfBytes_append_single (l : List UInt8) (x : UInt8) :
    natOfBytes (l ++ [x]) = natOfBytes l * 256 + x.toNat := by
  simp [natOfBytes, List.foldl_append]

theorem natOfBytes_natBytes (n : Nat) : natOfBytes (natBytes n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [natBytes_of_pos n h, natOfBytes_append_single, ih (n / 256) (by omega)]
      simp only [UInt8.toNat_ofNat']
      omega

/-- The bytes of a number above 0 start with a byte that is not zero. -/
theorem natBytes_head (n : Nat) (h : 0 < n) : ∃ x xs, natBytes n = x :: xs ∧ x ≠ 0 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [natBytes_of_pos n h]
    rcases Nat.eq_zero_or_pos (n / 256) with h0 | h0
    · rw [h0, natBytes_zero]
      refine ⟨UInt8.ofNat n, [], rfl, ?_⟩
      intro hx
      have := congrArg UInt8.toNat hx
      simp only [UInt8.toNat_ofNat', UInt8.toNat_zero] at this
      omega
    · obtain ⟨x, xs, hxs, hx⟩ := ih (n / 256) (by omega) h0
      exact ⟨x, xs ++ [UInt8.ofNat n], by rw [hxs]; rfl, hx⟩

theorem natOfBytes_pos (x : UInt8) (xs : List UInt8) (hx : x ≠ 0) : 0 < natOfBytes (x :: xs) := by
  rw [natOfBytes_cons]
  have : 0 < x.toNat := by
    rcases Nat.eq_zero_or_pos x.toNat with h | h
    · exact absurd (UInt8.toNat_inj.mp (by simpa using h)) hx
    · exact h
  have hp : 0 < 256 ^ xs.length := Nat.pow_pos (by omega)
  have := Nat.mul_pos ‹0 < x.toNat› hp
  omega

/-- A string with no leading zero byte is the bytes of the number it stands for. -/
theorem natBytes_natOfBytes (x : UInt8) (xs : List UInt8) (hx : x ≠ 0) :
    natBytes (natOfBytes (x :: xs)) = x :: xs := by
  obtain ⟨r, rfl⟩ : ∃ r, xs = r.reverse := ⟨xs.reverse, by simp⟩
  induction r with
  | nil =>
    rw [List.reverse_nil]
    have hlt := x.toNat_lt
    have hpos := natOfBytes_pos x [] hx
    have hv : natOfBytes [x] = x.toNat := by simp [natOfBytes]
    rw [hv] at hpos ⊢
    rw [natBytes_of_pos _ hpos, Nat.div_eq_of_lt hlt, natBytes_zero, UInt8.ofNat_toNat]
    rfl
  | cons y r ih =>
    rw [List.reverse_cons]
    generalize r.reverse = ys at ih ⊢
    have hy := y.toNat_lt
    have hpos := natOfBytes_pos x ys hx
    have hv : natOfBytes (x :: (ys ++ [y])) = natOfBytes (x :: ys) * 256 + y.toNat := by
      rw [← List.cons_append, natOfBytes_append_single]
    rw [hv, natBytes_of_pos _ (by omega)]
    have hdiv : (natOfBytes (x :: ys) * 256 + y.toNat) / 256 = natOfBytes (x :: ys) := by omega
    have hmod : UInt8.ofNat (natOfBytes (x :: ys) * 256 + y.toNat) = y := by
      apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_ofNat']
      omega
    rw [hdiv, hmod, ih]
    rfl

theorem natOf_natBytes (k : Nat) : natOf (natBytes k) = some k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; rfl
  · obtain ⟨x, xs, hxs, hx⟩ := natBytes_head k h
    rw [hxs]
    simp only [natOf, ite_eq_right hx]
    rw [← hxs, natOfBytes_natBytes]

/-- **R5.3** `natOf` reads a string as the integer `k` exactly when the string is `natBytes k`.
Outside the statement, proved beside it: `natBytes k` is big-endian (`natOfBytes_natBytes`),
`natBytes 0` is the empty string (`natBytes_zero`), and for `k` above 0 it starts with a byte
that is not zero (`natBytes_head`); so `natOf` refuses every string that starts with a zero
byte. That the Python reads integers the same way is tested, not proved (step S4a's
differential test). -/
theorem natOf_eq_some_iff (b : List UInt8) (k : Nat) : natOf b = some k ↔ b = natBytes k := by
  constructor
  · intro h
    cases b with
    | nil =>
      simp only [natOf, Option.some.injEq] at h
      subst h; rfl
    | cons x xs =>
      by_cases hx : x = 0
      · simp [natOf, hx] at h
      · simp only [natOf, ite_eq_right hx, Option.some.injEq] at h
        subst h
        exact (natBytes_natOfBytes x xs hx).symm
  · intro h
    subst h
    exact natOf_natBytes k

/-- The bytes of a number below 256^m take at most m bytes. -/
theorem natBytes_length_le (n m : Nat) (h : n < 256 ^ m) : (natBytes n).length ≤ m := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp [natBytes_zero]
  · obtain ⟨x, xs, hxs, hx⟩ := natBytes_head n h0
    have hval := natOfBytes_natBytes n
    rw [hxs, natOfBytes_cons] at hval
    have hxpos : 1 ≤ x.toNat := by
      rcases Nat.eq_zero_or_pos x.toNat with h1 | h1
      · exact absurd (UInt8.toNat_inj.mp (by simpa using h1)) hx
      · exact h1
    have hge : 256 ^ xs.length ≤ n := by
      have := Nat.mul_le_mul_right (256 ^ xs.length) hxpos
      omega
    have hlt : 256 ^ xs.length < 256 ^ m := Nat.lt_of_le_of_lt hge h
    have := (Nat.pow_lt_pow_iff_right (show 1 < 256 by omega)).mp hlt
    rw [hxs, List.length_cons]
    omega

/-- The bytes of a number above 0 are at least one byte. -/
theorem natBytes_length_pos (n : Nat) (h : 0 < n) : 0 < (natBytes n).length := by
  obtain ⟨x, xs, hxs, _⟩ := natBytes_head n h
  rw [hxs]; simp

/-! ## Taking bytes off the front -/

theorem takeBytes_append (p rest acc : List UInt8) :
    takeBytes p.length acc (p ++ rest) = some (acc.reverse ++ p, rest) := by
  induction p generalizing acc with
  | nil => simp [takeBytes]
  | cons x p ih => simp [takeBytes, ih]

theorem eq_of_takeBytes (n : Nat) (acc rest s after : List UInt8)
    (h : takeBytes n acc rest = some (s, after)) :
    ∃ p, p.length = n ∧ rest = p ++ after ∧ s = acc.reverse ++ p := by
  induction n generalizing acc rest with
  | zero =>
    simp only [takeBytes, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, rfl, by simp⟩
  | succ n ih =>
    cases rest with
    | nil => simp [takeBytes] at h
    | cons x rest =>
      simp only [takeBytes] at h
      obtain ⟨p, hlen, hrest, hs⟩ := ih _ _ h
      exact ⟨x :: p, by simp [hlen], by simp [hrest], by simp [hs]⟩

/-! ## Headers -/

theorem readLength_sound (n : Nat) (rest after : List UInt8) (len : Nat)
    (h : readLength n rest = some (len, after)) :
    rest = natBytes len ++ after ∧ (natBytes len).length = n ∧ 56 ≤ len := by
  unfold readLength at h
  split at h
  · simp at h
  · rename_i lb after' htake
    split at h
    · simp at h
    · rename_i len' hnat
      split at h
      · simp at h
      · rename_i hge
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨p, hlen, hrest, hs⟩ := eq_of_takeBytes _ _ _ _ _ htake
        simp only [List.reverse_nil, List.nil_append] at hs
        subst hs
        have hlb := (natOf_eq_some_iff _ _).mp hnat
        rw [← hlb]
        exact ⟨hrest, hlen, by omega⟩

theorem readLength_complete (len : Nat) (after : List UInt8) (h : 56 ≤ len) :
    readLength (natBytes len).length (natBytes len ++ after) = some (len, after) := by
  unfold readLength
  rw [takeBytes_append]
  simp only [List.reverse_nil, List.nil_append, natOf_natBytes]
  rw [ite_eq_right (by omega)]

theorem ofNat_of_eq_toNat (b0 : UInt8) (k : Nat) (h : k = b0.toNat) : UInt8.ofNat k = b0 := by
  subst h; exact UInt8.ofNat_toNat

theorem lengthPrefix_short (offset len : Nat) (h : len < 56) :
    lengthPrefix offset len = [UInt8.ofNat (offset + len)] := by
  simp only [lengthPrefix, h, ↓reduceIte]

theorem lengthPrefix_long (offset len : Nat) (h : 56 ≤ len) :
    lengthPrefix offset len = UInt8.ofNat (offset + 55 + (natBytes len).length) :: natBytes len := by
  simp only [lengthPrefix, show ¬ len < 56 by omega, ↓reduceIte]

/-- A length written in 1 to 8 bytes is below 2^64. -/
theorem lt_of_natBytes_length (len n : Nat) (hlen : (natBytes len).length = n) (h8 : n ≤ 8) :
    len < 2 ^ 64 := by
  have := natOfBytes_lt (natBytes len)
  rw [natOfBytes_natBytes, hlen] at this
  have hp : 256 ^ n ≤ 256 ^ 8 := Nat.pow_le_pow_right (by omega) h8
  have h2 : (2 : Nat) ^ 64 = 256 ^ 8 := by decide
  omega

/-- What `readHead` reads is a header that `lengthPrefix` writes, for a length below 2^64. -/
theorem readHead_sound (b0 : UInt8) (rest body : List UInt8) (isList : Bool) (len : Nat)
    (h128 : 128 ≤ b0.toNat) (h : readHead b0 rest = some (isList, len, body)) :
    b0 :: rest = lengthPrefix (if isList then 192 else 128) len ++ body ∧ len < 2 ^ 64 := by
  have hb := b0.toNat_lt
  unfold readHead at h
  by_cases h184 : b0.toNat < 184
  · -- a short string
    simp only [h184, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h1 h2 h3
    have e : UInt8.ofNat (128 + (b0.toNat - 128)) = b0 := ofNat_of_eq_toNat b0 _ (by omega)
    refine ⟨?_, by omega⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [lengthPrefix_short _ _ (by omega), e]
    rfl
  · by_cases h192 : b0.toNat < 192
    · -- a long string
      simp only [h184, h192, ↓reduceIte] at h
      split at h
      · simp at h
      · rename_i l a hread
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        subst h1 h2 h3
        obtain ⟨hrest, hlen, hge⟩ := readLength_sound _ _ _ _ hread
        have e : UInt8.ofNat (128 + 55 + (natBytes l).length) = b0 :=
          ofNat_of_eq_toNat b0 _ (by omega)
        refine ⟨?_, lt_of_natBytes_length l _ hlen (by omega)⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [lengthPrefix_long _ _ hge, e, hrest]
        rfl
    · by_cases h248 : b0.toNat < 248
      · -- a short list
        simp only [h184, h192, h248, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        subst h1 h2 h3
        have e : UInt8.ofNat (192 + (b0.toNat - 192)) = b0 := ofNat_of_eq_toNat b0 _ (by omega)
        refine ⟨?_, by omega⟩
        simp only [↓reduceIte]
        rw [lengthPrefix_short _ _ (by omega), e]
        rfl
      · -- a long list
        simp only [h184, h192, h248, ↓reduceIte] at h
        split at h
        · simp at h
        · rename_i l a hread
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨h1, h2, h3⟩ := h
          subst h1 h2 h3
          obtain ⟨hrest, hlen, hge⟩ := readLength_sound _ _ _ _ hread
          have e : UInt8.ofNat (192 + 55 + (natBytes l).length) = b0 :=
            ofNat_of_eq_toNat b0 _ (by omega)
          refine ⟨?_, lt_of_natBytes_length l _ hlen (by omega)⟩
          simp only [↓reduceIte]
          rw [lengthPrefix_long _ _ hge, e, hrest]
          rfl

theorem uint8_toNat_ofNat_of_lt (k : Nat) (h : k < 256) : (UInt8.ofNat k).toNat = k := by
  simp only [UInt8.toNat_ofNat']
  omega

/-! ## The encoding -/

theorem joinPieces_eq (ps : List (List UInt8)) (acc : List UInt8) :
    joinPieces ps acc = ps.reverse.flatten ++ acc := by
  induction ps generalizing acc with
  | nil => simp [joinPieces]
  | cons p ps ih => simp [joinPieces, ih]

theorem encodeItems_eq (items : List Item) (pieces : List (List UInt8)) :
    encodeItems items pieces = pieces.reverse.flatten ++ (items.map encode).flatten := by
  induction items generalizing pieces with
  | nil => simp [encodeItems, joinPieces_eq]
  | cons i is ih => simp [encodeItems, ih]

theorem encode_bytes (s : List UInt8) : encode (.bytes s) = encodeBytes s := by
  simp [encode]

/-- The encoding of a list: its header, then the encodings of its items, one after another. -/
theorem encode_list (items : List Item) :
    encode (.list items) =
      lengthPrefix 192 ((items.map encode).flatten).length ++ (items.map encode).flatten := by
  rw [encode.eq_2, encodeItems_eq]
  simp

theorem encodeBytes_low (x : UInt8) (h : x.toNat < 128) : encodeBytes [x] = [x] := by
  simp [encodeBytes, h]

/-- Any string but a single byte below 0x80 is encoded with a header. -/
theorem encodeBytes_eq (s : List UInt8) (h : ∀ x, s = [x] → 128 ≤ x.toNat) :
    encodeBytes s = lengthPrefix 128 s.length ++ s := by
  match s with
  | [] => rfl
  | [x] =>
    have hx := h x rfl
    simp only [encodeBytes, show ¬ x.toNat < 128 by omega, ↓reduceIte]
    rfl
  | x :: y :: zs => rfl

theorem lengthPrefix_ne_nil (offset len : Nat) : lengthPrefix offset len ≠ [] := by
  unfold lengthPrefix
  split <;> simp

theorem encode_length_pos (t : Item) : 0 < (encode t).length := by
  cases t with
  | bytes s =>
    rw [encode_bytes]
    by_cases h : ∃ x, s = [x] ∧ x.toNat < 128
    · obtain ⟨x, rfl, hx⟩ := h
      rw [encodeBytes_low x hx]
      simp
    · have hne : ∀ x, s = [x] → 128 ≤ x.toNat := by
        intro x hx
        apply Nat.le_of_not_lt
        intro hlt
        exact h ⟨x, hx, hlt⟩
      rw [encodeBytes_eq s hne]
      have := lengthPrefix_ne_nil 128 s.length
      cases hp : lengthPrefix 128 s.length with
      | nil => exact absurd hp this
      | cons _ _ => simp
  | list items =>
    rw [encode_list]
    have := lengthPrefix_ne_nil 192 ((items.map encode).flatten).length
    cases hp : lengthPrefix 192 ((items.map encode).flatten).length with
    | nil => exact absurd hp this
    | cons _ _ => simp

/-! ## Soundness: what `decode` accepts is the encoding of what it returns -/

/-- `decodeItem` reads the encoding of the item it returns, nested at most `depth` deep and with
every length below 2^64; `decodeItems` reads the encodings of the items it adds, one after
another. For every fuel. -/
theorem decode_sound (fuel : Nat) :
    (∀ depth b t after, decodeItem fuel depth b = some (t, after) →
      b = encode t ++ after ∧ t.depth ≤ depth ∧ t.LengthsFit) ∧
    (∀ depth acc b items, decodeItems fuel depth acc b = some items →
      ∃ ts, items = acc.reverse ++ ts ∧ b = (ts.map encode).flatten ∧
        ∀ i ∈ ts, i.depth ≤ depth ∧ i.LengthsFit) := by
  induction fuel with
  | zero =>
    refine ⟨fun depth b t after h => by simp [decodeItem] at h, fun depth acc b items h => ?_⟩
    cases b with
    | nil =>
      simp only [decodeItems, Option.some.injEq] at h
      exact ⟨[], by simp [h], by simp, by simp⟩
    | cons x b => simp [decodeItems] at h
  | succ fuel ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun depth b t after h => ?_, fun depth acc b items h => ?_⟩
    · cases b with
      | nil => simp [decodeItem] at h
      | cons b0 rest =>
        rw [decodeItem.eq_3] at h
        by_cases hlow : b0.toNat < 128
        · rw [ite_eq_left hlow, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨h1, h2⟩ := h
          subst h1 h2
          refine ⟨?_, by simp [depth_bytes], by rw [lengthsFit_bytes]; simp⟩
          rw [encode_bytes, encodeBytes_low b0 hlow]
          rfl
        · rw [ite_eq_right hlow] at h
          split at h
          · simp at h
          · rename_i isList len body hhead
            obtain ⟨hpre, hlt⟩ := readHead_sound b0 rest body isList len (by omega) hhead
            split at h
            · simp at h
            · rename_i payload after' htake
              obtain ⟨p, hplen, hbody, hpay⟩ := eq_of_takeBytes _ _ _ _ _ htake
              simp only [List.reverse_nil, List.nil_append] at hpay
              subst payload
              subst hbody
              cases isList
              · -- a string
                simp only [Bool.false_eq_true, ↓reduceIte] at h hpre
                split at h
                · rename_i x
                  by_cases hx : x.toNat < 128
                  · rw [ite_eq_left hx] at h
                    simp at h
                  · rw [ite_eq_right hx, Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨h1, h2⟩ := h
                    subst h1 h2
                    refine ⟨?_, by simp [depth_bytes], by rw [lengthsFit_bytes]; simp⟩
                    rw [encode_bytes, encodeBytes_eq [x] (by
                      intro y hy
                      simp only [List.cons.injEq, and_true] at hy
                      subst hy
                      omega), hpre, hplen]
                    simp
                · rename_i hnot
                  rw [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨h1, h2⟩ := h
                  subst h1 h2
                  refine ⟨?_, by simp [depth_bytes], by rw [lengthsFit_bytes, hplen]; exact hlt⟩
                  rw [encode_bytes, encodeBytes_eq p (fun x hx => absurd hx (hnot x)), hpre, hplen]
                  simp
              · -- a list
                simp only [↓reduceIte] at h hpre
                split at h
                · simp at h
                · rename_i d
                  split at h
                  · simp at h
                  · rename_i items hitems
                    rw [Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨h1, h2⟩ := h
                    subst h1 h2
                    obtain ⟨ts, hts, hp, hmem⟩ := ih2 d [] p items hitems
                    simp only [List.reverse_nil, List.nil_append] at hts
                    subst hts
                    refine ⟨?_, ?_, ?_⟩
                    · rw [encode_list, ← hp, hpre, hplen]
                      simp
                    · rw [depth_list]
                      have := (depthList_le_iff items d).mpr (fun i hi => (hmem i hi).1)
                      omega
                    · rw [lengthsFit_list, listFits_iff, ← hp, hplen]
                      exact ⟨hlt, fun i hi => (hmem i hi).2⟩
    · cases b with
      | nil =>
        simp only [decodeItems, Option.some.injEq] at h
        exact ⟨[], by simp [h], by simp, by simp⟩
      | cons x b =>
        rw [decodeItems.eq_3 _ _ _ _ (by simp)] at h
        split at h
        · simp at h
        · rename_i i rest hi
          obtain ⟨hb, hdi, hfi⟩ := ih1 depth (x :: b) i rest hi
          obtain ⟨ts, hts, hrest, hmem⟩ := ih2 depth (i :: acc) rest items h
          refine ⟨i :: ts, by simp [hts], by rw [hb, hrest]; simp, ?_⟩
          intro j hj
          simp only [List.mem_cons] at hj
          rcases hj with hj | hj
          · subst hj
            exact ⟨hdi, hfi⟩
          · exact hmem j hj

/-- What `decode` accepts is nested at most `maxDepth` deep, and every length in it is below
2^64. -/
theorem decode_some (b : List UInt8) (t : Item) (h : decode b = some t) :
    encode t = b ∧ t.depth ≤ maxDepth ∧ t.LengthsFit := by
  unfold decode at h
  split at h
  · rename_i t' heq
    rw [Option.some.injEq] at h
    subst h
    obtain ⟨hb, hd, hf⟩ := (decode_sound _).1 _ _ _ _ heq
    rw [List.append_nil] at hb
    exact ⟨hb.symm, hd, hf⟩
  · simp at h

/-- **R5.1** Whatever `decode` accepts, encoding what it returns gives back the input, byte for
byte. The statement has no hypothesis on the input: the depth bound and the fuel are inside
`decode`. Outside the statement: that the transaction's decoder calls this `decode` (step S4b's
R5.4), and that `decode` and `encode` agree with the Python's RLP (tested, not proved). -/
theorem encode_of_decode (b : List UInt8) (t : Item) (h : decode b = some t) : encode t = b :=
  (decode_some b t h).1

/-! ## Completeness: `decode` reads back every encoding of an item it may return -/

/-- `readHead` reads back every header of a string that `lengthPrefix` writes. -/
theorem readHead_string (len : Nat) (body : List UInt8) (h : len < 2 ^ 64) :
    ∃ b0 hdr, lengthPrefix 128 len = b0 :: hdr ∧ 128 ≤ b0.toNat ∧
      readHead b0 (hdr ++ body) = some (false, len, body) := by
  by_cases hs : len < 56
  · have hb : (UInt8.ofNat (128 + len)).toNat = 128 + len := uint8_toNat_ofNat_of_lt _ (by omega)
    refine ⟨UInt8.ofNat (128 + len), [], lengthPrefix_short _ _ hs, by omega, ?_⟩
    unfold readHead
    rw [hb, ite_eq_left (show 128 + len < 184 by omega), List.nil_append,
      show 128 + len - 128 = len by omega]
  · have hge : 56 ≤ len := by omega
    have hpos := natBytes_length_pos len (by omega)
    have h8 : (natBytes len).length ≤ 8 :=
      natBytes_length_le len 8 (by have h2 : (2 : Nat) ^ 64 = 256 ^ 8 := (by decide); omega)
    have hb : (UInt8.ofNat (128 + 55 + (natBytes len).length)).toNat =
        128 + 55 + (natBytes len).length := uint8_toNat_ofNat_of_lt _ (by omega)
    refine ⟨UInt8.ofNat (128 + 55 + (natBytes len).length), natBytes len,
      lengthPrefix_long _ _ hge, by omega, ?_⟩
    unfold readHead
    rw [hb, ite_eq_right (show ¬ (128 + 55 + (natBytes len).length < 184) by omega),
      ite_eq_left (show 128 + 55 + (natBytes len).length < 192 by omega),
      show 128 + 55 + (natBytes len).length - 183 = (natBytes len).length by omega,
      readLength_complete len body hge]

/-- `readHead` reads back every header of a list that `lengthPrefix` writes. -/
theorem readHead_list (len : Nat) (body : List UInt8) (h : len < 2 ^ 64) :
    ∃ b0 hdr, lengthPrefix 192 len = b0 :: hdr ∧ 128 ≤ b0.toNat ∧
      readHead b0 (hdr ++ body) = some (true, len, body) := by
  by_cases hs : len < 56
  · have hb : (UInt8.ofNat (192 + len)).toNat = 192 + len := uint8_toNat_ofNat_of_lt _ (by omega)
    refine ⟨UInt8.ofNat (192 + len), [], lengthPrefix_short _ _ hs, by omega, ?_⟩
    unfold readHead
    rw [hb, ite_eq_right (show ¬ (192 + len < 184) by omega),
      ite_eq_right (show ¬ (192 + len < 192) by omega),
      ite_eq_left (show 192 + len < 248 by omega), List.nil_append,
      show 192 + len - 192 = len by omega]
  · have hge : 56 ≤ len := by omega
    have hpos := natBytes_length_pos len (by omega)
    have h8 : (natBytes len).length ≤ 8 :=
      natBytes_length_le len 8 (by have h2 : (2 : Nat) ^ 64 = 256 ^ 8 := (by decide); omega)
    have hb : (UInt8.ofNat (192 + 55 + (natBytes len).length)).toNat =
        192 + 55 + (natBytes len).length := uint8_toNat_ofNat_of_lt _ (by omega)
    refine ⟨UInt8.ofNat (192 + 55 + (natBytes len).length), natBytes len,
      lengthPrefix_long _ _ hge, by omega, ?_⟩
    unfold readHead
    rw [hb, ite_eq_right (show ¬ (192 + 55 + (natBytes len).length < 184) by omega),
      ite_eq_right (show ¬ (192 + 55 + (natBytes len).length < 192) by omega),
      ite_eq_right (show ¬ (192 + 55 + (natBytes len).length < 248) by omega),
      show 192 + 55 + (natBytes len).length - 247 = (natBytes len).length by omega,
      readLength_complete len body hge]

/-- `decodeItem` reads back the encoding of an item nested at most `depth` deep with every
length below 2^64, whatever follows it, given fuel of at least twice its length less one;
`decodeItems` reads back the encodings of such items, one after another, given fuel of at least
twice their length. -/
theorem decode_complete (fuel : Nat) :
    (∀ depth t after, t.depth ≤ depth → t.LengthsFit → 2 * (encode t).length ≤ fuel + 1 →
      decodeItem fuel depth (encode t ++ after) = some (t, after)) ∧
    (∀ depth acc items, (∀ i ∈ items, i.depth ≤ depth ∧ i.LengthsFit) →
      2 * ((items.map encode).flatten).length ≤ fuel →
      decodeItems fuel depth acc (items.map encode).flatten = some (acc.reverse ++ items)) := by
  induction fuel with
  | zero =>
    refine ⟨fun depth t after _ _ hf => ?_, fun depth acc items _ hf => ?_⟩
    · have := encode_length_pos t
      omega
    · cases items with
      | nil => simp [decodeItems]
      | cons i is =>
        have := encode_length_pos i
        simp only [List.map_cons, List.flatten_cons, List.length_append] at hf
        omega
  | succ fuel ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun depth t after hd hfit hf => ?_, fun depth acc items hmem hf => ?_⟩
    · cases t with
      | bytes s =>
        rw [lengthsFit_bytes] at hfit
        rw [encode_bytes]
        by_cases hsingle : ∃ x, s = [x] ∧ x.toNat < 128
        · obtain ⟨x, rfl, hx⟩ := hsingle
          rw [encodeBytes_low x hx, List.singleton_append, decodeItem.eq_3, ite_eq_left hx]
        · have hne : ∀ x, s = [x] → 128 ≤ x.toNat := by
            intro x hx
            apply Nat.le_of_not_lt
            intro hlt
            exact hsingle ⟨x, hx, hlt⟩
          obtain ⟨b0, hdr, hpre, h128, hhead⟩ := readHead_string s.length (s ++ after) hfit
          rw [encodeBytes_eq s hne, hpre, List.append_assoc, List.cons_append, decodeItem.eq_3,
            ite_eq_right (show ¬ b0.toNat < 128 by omega), hhead]
          simp only [takeBytes_append, List.reverse_nil, List.nil_append, Bool.false_eq_true,
            ↓reduceIte]
          split
          next _ x =>
            have := hne x rfl
            rw [ite_eq_right (show ¬ x.toNat < 128 by omega)]
          next => rfl
      | list items =>
        rw [lengthsFit_list, listFits_iff] at hfit
        obtain ⟨hplen, hfits⟩ := hfit
        rw [depth_list] at hd
        obtain ⟨d, rfl⟩ : ∃ d, depth = d + 1 := ⟨depth - 1, by omega⟩
        have hdl : ∀ i ∈ items, i.depth ≤ d := (depthList_le_iff items d).mp (by omega)
        obtain ⟨b0, hdr, hpre, h128, hhead⟩ :=
          readHead_list ((items.map encode).flatten).length ((items.map encode).flatten ++ after)
            hplen
        have hlen : (encode (.list items)).length =
            hdr.length + 1 + ((items.map encode).flatten).length := by
          rw [encode_list, hpre, List.length_append, List.length_cons]
        rw [encode_list, hpre, List.append_assoc, List.cons_append, decodeItem.eq_3,
          ite_eq_right (show ¬ b0.toNat < 128 by omega), hhead]
        simp only [takeBytes_append, List.reverse_nil, List.nil_append, ↓reduceIte]
        rw [ih2 d [] items (fun i hi => ⟨hdl i hi, hfits i hi⟩) (by omega)]
        simp
    · cases items with
      | nil => simp [decodeItems]
      | cons i is =>
        have hpos := encode_length_pos i
        simp only [List.map_cons, List.flatten_cons, List.length_append] at hf ⊢
        have hne : encode i ++ (is.map encode).flatten ≠ [] := by
          cases he : encode i with
          | nil => rw [he] at hpos; simp at hpos
          | cons a l => simp
        have hi := hmem i (by simp)
        rw [decodeItems.eq_3 _ _ _ _ hne, ih1 depth i _ hi.1 hi.2 (by omega)]
        simp only
        rw [ih2 depth (i :: acc) is (fun j hj => hmem j (by simp [hj])) (by omega)]
        simp

/-- **R5.2** Every item whose lists are nested at most `maxDepth` (4) deep and in which every
length is below 2^64 (`Item.LengthsFit`) is decoded back from its encoding. So R5.1 does not
hold merely because `decode` refuses everything. Outside the statement: the Python decoder
accepts deeper nesting, and ethereum.py then gives `encoding` because no transaction of its one
shape nests deeper than 4 ; rlp 5.0.0 cannot encode a length of 2^64 or more (rlp/codec.py,
`length_prefix`: "Length greater than 256**8"). -/
theorem decode_encode (t : Item) (hd : t.depth ≤ maxDepth) (hfit : t.LengthsFit) :
    decode (encode t) = some t := by
  unfold decode
  have h := (decode_complete (2 * (encode t).length)).1 maxDepth t [] hd hfit (by omega)
  rw [List.append_nil] at h
  simp [h]

/-- `decode` accepts exactly the encodings of the items nested at most `maxDepth` deep with
every length below 2^64, and returns that item. -/
theorem decode_eq_some_iff (b : List UInt8) (t : Item) :
    decode b = some t ↔ encode t = b ∧ t.depth ≤ maxDepth ∧ t.LengthsFit := by
  constructor
  · exact decode_some b t
  · rintro ⟨rfl, hd, hfit⟩
    exact decode_encode t hd hfit

end Checker.Rlp
