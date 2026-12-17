/-
The encoder of the fields, `frame`, and the proof that it and the parser of
`Checker/Frame.lean` are inverse. `frame` is defined here and not in an executable file: the
module only reads fields. The theorems and the tests use it to say what a call is.

A proof file: never linked into the WebAssembly module.
-/
module

public import CODE.Checker.Arith
public import CODE.Checker.Frame

public section

namespace Checker

/-- The fields as bytes: for each field its length as 4 big-endian bytes, then the field. -/
@[expose] def frame (fields : List (List UInt8)) : List UInt8 :=
  fields.flatMap fun field => bytesOfNat 4 field.length ++ field

theorem frame_nil : frame [] = [] := rfl

theorem frame_cons (f : List UInt8) (fs : List (List UInt8)) :
    frame (f :: fs) = bytesOfNat 4 f.length ++ (f ++ frame fs) := by
  simp [frame]

/-! ## Four bytes and the number they stand for -/

theorem natOfBytes_four (b0 b1 b2 b3 : UInt8) :
    natOfBytes [b0, b1, b2, b3] =
      ((b0.toNat * 256 + b1.toNat) * 256 + b2.toNat) * 256 + b3.toNat := by
  simp [natOfBytes]

theorem bytesOfNat_four (n : Nat) :
    bytesOfNat 4 n = [UInt8.ofNat (n / 256 ^ 3), UInt8.ofNat (n / 256 ^ 2),
      UInt8.ofNat (n / 256 ^ 1), UInt8.ofNat (n / 256 ^ 0)] := rfl

/-- Four bytes stand for a number below 2^32. -/
theorem natOfBytes_four_lt (b0 b1 b2 b3 : UInt8) : natOfBytes [b0, b1, b2, b3] < 2 ^ 32 := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  rw [natOfBytes_four]
  omega

/-- A number below 2^32 is read back from its four bytes. -/
theorem natOfBytes_bytesOfNat_four (n : Nat) (h : n < 2 ^ 32) :
    natOfBytes (bytesOfNat 4 n) = n := by
  rw [bytesOfNat_four, natOfBytes_four]
  simp only [UInt8.toNat_ofNat']
  omega

/-- A number is the byte `b` when its lowest byte is. -/
theorem ofNat_eq_of_toNat {n : Nat} {b : UInt8} (h : n % 256 = b.toNat) : UInt8.ofNat n = b := by
  apply UInt8.toNat_inj.mp
  simpa using h

/-- Four bytes are the four bytes of the number they stand for. -/
theorem bytesOfNat_natOfBytes_four (b0 b1 b2 b3 : UInt8) :
    bytesOfNat 4 (natOfBytes [b0, b1, b2, b3]) = [b0, b1, b2, b3] := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  rw [bytesOfNat_four, natOfBytes_four]
  simp only [List.cons.injEq, and_true]
  exact ⟨ofNat_eq_of_toNat (by omega), ofNat_eq_of_toNat (by omega), ofNat_eq_of_toNat (by omega),
    ofNat_eq_of_toNat (by omega)⟩

/-! ## The number of fields -/

/-- Every field takes at least four bytes. -/
theorem length_le_length_frame (fs : List (List UInt8)) : fs.length ≤ (frame fs).length := by
  induction fs with
  | nil => simp [frame_nil]
  | cons f fs ih =>
    rw [frame_cons, bytesOfNat_four]
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega

/-! ## Cutting one field off the front -/

/-- `splitField` takes a field off the front of the bytes: as many bytes as the field has, put
after what `acc` holds (in reverse order), and the bytes after the field stay. -/
theorem splitField_append (f rest acc : List UInt8) :
    splitField f.length acc (f ++ rest) = some (acc.reverse ++ f, rest) := by
  induction f generalizing acc with
  | nil => simp [splitField]
  | cons x f ih => simp [splitField, ih]

/-- Whatever `splitField` returns is `n` bytes of the front of `rest`, after what `acc` holds
(in reverse order), and the bytes after them. -/
theorem eq_of_splitField (n : Nat) (acc rest field after : List UInt8)
    (h : splitField n acc rest = some (field, after)) :
    ∃ f, f.length = n ∧ rest = f ++ after ∧ field = acc.reverse ++ f := by
  induction n generalizing acc rest with
  | zero =>
    simp only [splitField, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, rfl, by simp⟩
  | succ n ih =>
    cases rest with
    | nil => simp [splitField] at h
    | cons x rest =>
      simp only [splitField] at h
      obtain ⟨f, hlen, hrest, hfield⟩ := ih _ _ h
      exact ⟨x :: f, by simp [hlen], by simp [hrest], by simp [hfield]⟩

/-- The pieces, the last first, joined in order in front of `acc`. -/
theorem joinPieces_eq (ps : List (List UInt8)) (acc : List UInt8) :
    joinPieces ps acc = ps.reverse.flatten ++ acc := by
  induction ps generalizing acc with
  | nil => simp [joinPieces]
  | cons p ps ih => simp [joinPieces, ih]

/-- `takeField` takes a field off the front of the bytes, whatever the size of its pieces: the
field, after the pieces that `pieces` holds (the last first), and the bytes after the field. -/
theorem takeField_append (fuel : Nat) (f rest : List UInt8) (pieces : List (List UInt8))
    (hfuel : f.length ≤ fuel) :
    takeField fuel f.length pieces (f ++ rest) = some (pieces.reverse.flatten ++ f, rest) := by
  induction fuel generalizing f pieces with
  | zero =>
    have hf : f = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hf
    simp [takeField, joinPieces_eq]
  | succ fuel ih =>
    match f, hfuel with
    | [], _ => simp [takeField, joinPieces_eq]
    | x :: g, hfuel =>
      simp only [List.length_cons] at hfuel ⊢
      simp only [takeField]
      have hsize : (if g.length + 1 ≤ 256 then g.length + 1 else 256) ≤ (x :: g).length := by
        simp only [List.length_cons]; split <;> omega
      have hpos : 0 < (if g.length + 1 ≤ 256 then g.length + 1 else 256) := by split <;> omega
      generalize hs : (if g.length + 1 ≤ 256 then g.length + 1 else 256) = size at hsize hpos
      have hsplit : x :: g ++ rest =
          (x :: g).take size ++ ((x :: g).drop size ++ rest) := by
        rw [← List.append_assoc, List.take_append_drop]
      have hlen : ((x :: g).take size).length = size := by
        rw [List.length_take]; omega
      have hpiece := splitField_append ((x :: g).take size) ((x :: g).drop size ++ rest) []
      rw [hlen, List.reverse_nil, List.nil_append] at hpiece
      rw [hsplit, hpiece]
      have hdrop : ((x :: g).drop size).length = g.length + 1 - size := by
        simp only [List.length_drop, List.length_cons]
      have hnext := ih ((x :: g).drop size) ((x :: g).take size :: pieces) (by rw [hdrop]; omega)
      rw [hdrop] at hnext
      simp only [hnext, List.reverse_cons, List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.append_assoc, List.take_append_drop]

/-- Whatever `takeField` returns is `n` bytes of the front of `rest`, after the pieces that
`pieces` holds (the last first), and the bytes after them. -/
theorem eq_of_takeField (fuel n : Nat) (pieces : List (List UInt8)) (rest field after : List UInt8)
    (h : takeField fuel n pieces rest = some (field, after)) :
    ∃ f, f.length = n ∧ rest = f ++ after ∧ field = pieces.reverse.flatten ++ f := by
  induction fuel generalizing n pieces rest with
  | zero =>
    cases n with
    | zero =>
      simp only [takeField, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, by simp, by simp [joinPieces_eq]⟩
    | succ n => simp [takeField] at h
  | succ fuel ih =>
    cases n with
    | zero =>
      simp only [takeField, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, by simp, by simp [joinPieces_eq]⟩
    | succ n =>
      simp only [takeField] at h
      split at h
      · next piece after' hsplit =>
        obtain ⟨g, hglen, hrest, hpiece⟩ := eq_of_splitField _ _ _ _ _ hsplit
        obtain ⟨k, hklen, hafter, hfield⟩ := ih _ _ _ h
        simp only [List.reverse_nil, List.nil_append] at hpiece
        subst hpiece
        refine ⟨piece ++ k, ?_, ?_, ?_⟩
        · simp only [List.length_append, hglen, hklen]
          split <;> omega
        · rw [hrest, hafter, List.append_assoc]
        · rw [hfield]
          simp
      · simp at h

/-! ## The parser and the encoder are inverse -/

/-- With fuel for every field, the parser reads back what `frame` wrote, after the fields that
`acc` holds (in reverse order). -/
theorem parseFields_frame (fs : List (List UInt8)) (fuel : Nat) (acc : List (List UInt8))
    (hfuel : fs.length ≤ fuel) (h : ∀ f ∈ fs, f.length < 2 ^ 32) :
    parseFields fuel acc (frame fs) = some (acc.reverse ++ fs) := by
  induction fs generalizing fuel acc with
  | nil => cases fuel <;> simp [frame_nil, parseFields]
  | cons f fs ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel =>
      have hf : f.length < 2 ^ 32 := h f List.mem_cons_self
      have hn := natOfBytes_bytesOfNat_four f.length hf
      rw [frame_cons]
      rw [bytesOfNat_four] at hn ⊢
      simp only [List.cons_append, List.nil_append, parseFields, hn,
        takeField_append f.length f (frame fs) [] (Nat.le_refl _), List.reverse_nil,
        List.flatten_nil, List.nil_append]
      rw [ih fuel (f :: acc) (by simpa using hfuel) (fun g hg => h g (List.mem_cons_of_mem _ hg))]
      simp

/-- Whatever the parser accepts is `frame` of the fields it adds to `acc`, and every field it
adds is shorter than 2^32 bytes. -/
theorem frame_of_parseFields (fuel : Nat) (acc : List (List UInt8)) (b : List UInt8)
    (out : List (List UInt8)) (h : parseFields fuel acc b = some out) :
    ∃ fs, out = acc.reverse ++ fs ∧ b = frame fs ∧ ∀ f ∈ fs, f.length < 2 ^ 32 := by
  induction fuel generalizing acc b with
  | zero =>
    cases b with
    | nil =>
      simp only [parseFields, Option.some.injEq] at h
      exact ⟨[], by simp [h], by simp [frame_nil], by simp⟩
    | cons x xs => simp [parseFields] at h
  | succ fuel ih =>
    match b, h with
    | [], h =>
      simp only [parseFields, Option.some.injEq] at h
      exact ⟨[], by simp [h], by simp [frame_nil], by simp⟩
    | [_], h => simp [parseFields] at h
    | [_, _], h => simp [parseFields] at h
    | [_, _, _], h => simp [parseFields] at h
    | b0 :: b1 :: b2 :: b3 :: rest, h =>
      simp only [parseFields] at h
      split at h
      · next field after hsplit =>
        obtain ⟨fs, hout, hafter, hlt⟩ := ih _ _ h
        obtain ⟨f, hlen, hrest, hfield⟩ := eq_of_takeField _ _ _ _ _ _ hsplit
        simp only [List.reverse_nil, List.flatten_nil, List.nil_append] at hfield
        subst hfield
        refine ⟨field :: fs, by simp [hout], ?_, ?_⟩
        · rw [frame_cons, hlen, bytesOfNat_natOfBytes_four, hrest, hafter]
          rfl
        · intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · rw [hlen]; exact natOfBytes_four_lt b0 b1 b2 b3
          · exact hlt g hg
      · simp at h

/-- Parsing `frame fs` gives `fs`, when every field is shorter than 2^32 bytes. -/
theorem unframe_frame (fs : List (List UInt8)) (h : ∀ f ∈ fs, f.length < 2 ^ 32) :
    unframe (frame fs) = some fs := by
  unfold unframe
  rw [parseFields_frame fs _ [] (length_le_length_frame fs) h]
  simp

/-- Whatever parses is `frame` of what it parses to. -/
theorem frame_of_unframe (b : List UInt8) (fs : List (List UInt8)) (h : unframe b = some fs) :
    b = frame fs := by
  obtain ⟨fs', hout, hb, _⟩ := frame_of_parseFields _ [] b fs h
  simp only [List.reverse_nil, List.nil_append] at hout
  rw [hout]
  exact hb

/-- Every field that the parser returns is shorter than 2^32 bytes. -/
theorem length_lt_of_unframe (b : List UInt8) (fs : List (List UInt8)) (h : unframe b = some fs) :
    ∀ f ∈ fs, f.length < 2 ^ 32 := by
  obtain ⟨fs', hout, _, hlt⟩ := frame_of_parseFields _ [] b fs h
  simp only [List.reverse_nil, List.nil_append] at hout
  rw [hout]
  exact hlt

end Checker
