/-
What is proved about `Checker.Sha256Stream` (Checker/Sha256Stream.lean): the digest of a file
hashed in chunks is `sha256` of the whole file, whatever the chunks (requirement X19). The proof follows the hash value through the chunks: after the bytes `M`, the state holds
what `sha256` holds after the whole blocks of `M` (`Sha256Stream.Holds`), and `final` then makes
the same last steps as `sha256`.

That `sha256` is SHA-256 is not proved (the top of `Checker/Sha256.lean` says how it is tested).

A proof file: never linked into the WebAssembly module.
-/
module

public import CODE.Checker.Sha256Stream
import Init.Data.ByteArray.Lemmas

public section

namespace Checker

/-- `ByteArray.toList` lists the bytes of the array in order. -/
theorem ByteArray.toList_loop_eq (b : ByteArray) (i : Nat) (r : List UInt8) (hi : i ≤ b.size) :
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  -- by induction on the bytes left, with the definition's own equation (no functional induction:
  -- its principle would be a new declaration named `ByteArray.toList.loop._unary...` here)
  induction hk : b.size - i generalizing i r with
  | zero =>
    have h : ¬ i < b.size := by omega
    rw [ByteArray.toList.loop, ite_eq_right h]
    have : b.data.toList.drop i = [] := by
      apply List.drop_eq_nil_of_le
      simp
      omega
    simp [this]
  | succ k ih =>
    have h : i < b.size := by omega
    rw [ByteArray.toList.loop, ite_eq_left h, ih (i + 1) _ (by omega) (by omega)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    have h' : i < b.data.toList.length := by simpa using h
    rw [List.drop_eq_getElem_cons h']
    have hd : i < b.data.size := h
    cases b with
    | mk bs =>
      simp only [ByteArray.get!]
      rw [getElem!_pos bs i hd]
      simp

theorem ByteArray.toList_eq_data (b : ByteArray) : b.toList = b.data.toList := by
  simp [ByteArray.toList, ByteArray.toList_loop_eq b 0 [] (Nat.zero_le _)]

theorem ByteArray.length_toList (b : ByteArray) : b.toList.length = b.size := by
  rw [ByteArray.toList_eq_data, Array.length_toList]
  rfl

namespace Sha256Stream

/-- `bytesBelow b n acc` is the first `n` bytes of `b`, then `acc`. -/
theorem bytesBelow_eq (b : ByteArray) (n : Nat) (acc : List UInt8) (hn : n ≤ b.size) :
    bytesBelow b n acc = b.data.toList.take n ++ acc := by
  induction n generalizing acc with
  | zero => simp [bytesBelow]
  | succ n ih =>
    have h : n < b.size := by omega
    simp only [bytesBelow, h, dite_true]
    rw [ih _ (by omega)]
    have h' : n < b.data.toList.length := by simpa using h
    rw [List.take_add_one, List.getElem?_eq_getElem h']
    simp [ByteArray.get]

/-- Every byte of a chunk, in order. -/
theorem bytesBelow_size (b : ByteArray) : bytesBelow b b.size [] = b.toList := by
  rw [bytesBelow_eq b b.size [] (Nat.le_refl _), ByteArray.toList_eq_data, List.append_nil]
  apply List.take_of_length_le
  rw [Array.length_toList]
  exact Nat.le_refl _

end Sha256Stream

namespace Sha256

/-- With at least `4 * n` bytes, `blockWords n` takes the first `4 * n` of them, and bytes put
after them change only what is left. -/
theorem blockWords_of_le (n : Nat) (m : List UInt8) (h : 4 * n ≤ m.length) :
    ∃ ws, blockWords n m = some (ws, m.drop (4 * n)) ∧
      ∀ c, blockWords n (m ++ c) = some (ws, m.drop (4 * n) ++ c) := by
  induction n generalizing m with
  | zero => exact ⟨[], by simp [blockWords], fun c => by simp [blockWords]⟩
  | succ n ih =>
    match m, h with
    | b0 :: b1 :: b2 :: b3 :: rest, h =>
      have hr : 4 * n ≤ rest.length := by simp at h; omega
      obtain ⟨ws, h1, h2⟩ := ih rest hr
      refine ⟨word b0 b1 b2 b3 :: ws, ?_, fun c => ?_⟩
      · have : 4 * (n + 1) = 4 * n + 4 := by omega
        simp [blockWords, h1, this]
      · have : 4 * (n + 1) = 4 * n + 4 := by omega
        simp [blockWords, h2, this]

/-- With at least `64 * k` bytes, `absorb k` takes `k` whole blocks and leaves the rest. -/
theorem absorb_snd (k : Nat) (m : List UInt8) (s : State) (h : 64 * k ≤ m.length) :
    (absorb k m s).2 = m.drop (64 * k) := by
  induction k generalizing m s with
  | zero => simp [absorb]
  | succ k ih =>
    obtain ⟨ws, h1, -⟩ := blockWords_of_le 16 m (by omega)
    simp only [absorb, h1]
    rw [ih _ _ (by simp; omega)]
    simp [List.drop_drop]
    congr 1
    omega

/-- Bytes put after the first `64 * k` change only what `absorb k` leaves. -/
theorem absorb_append (k : Nat) (m c : List UInt8) (s : State) (h : 64 * k ≤ m.length) :
    absorb k (m ++ c) s = ((absorb k m s).1, (absorb k m s).2 ++ c) := by
  induction k generalizing m s with
  | zero => simp [absorb]
  | succ k ih =>
    obtain ⟨ws, h1, h2⟩ := blockWords_of_le 16 m (by omega)
    simp only [absorb, h1, h2]
    exact ih _ _ (by simp; omega)

/-- `absorb (k + j)` is `absorb k`, then `absorb j` on what is left, when there are `k` whole
blocks. -/
theorem absorb_add (k j : Nat) (m : List UInt8) (s : State) (h : 64 * k ≤ m.length) :
    absorb (k + j) m s = absorb j (absorb k m s).2 (absorb k m s).1 := by
  induction k generalizing m s with
  | zero => simp [absorb]
  | succ k ih =>
    obtain ⟨ws, h1, -⟩ := blockWords_of_le 16 m (by omega)
    rw [show k + 1 + j = (k + j) + 1 by omega]
    simp only [absorb, h1]
    exact ih _ _ (by simp; omega)

end Sha256

namespace Sha256Stream

/-- The state `s` holds what `sha256` holds after the whole blocks of the bytes `m`: the hash
value and the bytes after them, and the number of bytes. -/
def Holds (s : Sha256Stream) (m : List UInt8) : Prop :=
  s.length = m.length ∧ Sha256.absorb (m.length / 64) m Sha256.init = (s.state, s.pending)

theorem holds_init : Holds init [] := by
  simp [Holds, init, Sha256.absorb]

theorem holds_update {s : Sha256Stream} {m : List UInt8} (h : Holds s m) (c : ByteArray) :
    Holds (s.update c) (m ++ c.toList) := by
  obtain ⟨hlen, habs⟩ := h
  have hq : 64 * (m.length / 64) ≤ m.length := Nat.mul_div_le m.length 64
  have hp : s.pending = m.drop (64 * (m.length / 64)) := by
    have := Sha256.absorb_snd (m.length / 64) m Sha256.init hq
    rw [habs] at this
    exact this
  have hplen : s.pending.length = m.length - 64 * (m.length / 64) := by
    rw [hp, List.length_drop]
  refine ⟨?_, ?_⟩
  · simp [update, hlen, ByteArray.length_toList]
  · simp only [update, bytesBelow_size]
    have hlen' : (m ++ c.toList).length / 64 =
        m.length / 64 + (s.pending ++ c.toList).length / 64 := by
      simp only [List.length_append]
      omega
    rw [hlen', Sha256.absorb_add _ _ _ _ (by simp; omega),
      Sha256.absorb_append _ _ _ _ hq, habs]

theorem holds_foldl (cs : List ByteArray) {s : Sha256Stream} {m : List UInt8} (h : Holds s m) :
    Holds (cs.foldl update s) (m ++ (cs.map ByteArray.toList).flatten) := by
  induction cs generalizing s m with
  | nil => simpa using h
  | cons c cs ih =>
    have := ih (holds_update h c)
    simpa [List.append_assoc] using this

theorem final_of_holds {s : Sha256Stream} {m : List UInt8} (h : Holds s m) :
    s.final = sha256 m := by
  obtain ⟨hlen, habs⟩ := h
  simp only [final, sha256, habs, hlen]

/-- **X19** (the proof). The digest of a file hashed in chunks is the SHA-256 of the whole file,
whatever the chunks. -/
theorem final_foldl_update (chunks : List ByteArray) :
    (chunks.foldl update init).final = sha256 (chunks.map ByteArray.toList).flatten := by
  have := final_of_holds (holds_foldl chunks holds_init)
  simpa using this

end Sha256Stream

end Checker
