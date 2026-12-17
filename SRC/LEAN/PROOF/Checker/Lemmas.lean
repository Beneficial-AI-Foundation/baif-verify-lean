/-
Lemmas about the executable definitions. A proof file: never linked into the WebAssembly
module, so it is not a `prelude` file and may use all of Init and every core tactic.
-/
module

public import CODE.Checker.Protocol
public import CODE.Checker.Arith

public section

namespace Checker

/-! ## Facts about single bytes, checked for all 256 values by the kernel -/

/-- A statement about every byte follows from the 256 cases. -/
theorem forall_uint8 {P : UInt8 → Prop} (h : ∀ n, n < 256 → P (UInt8.ofNat n)) (b : UInt8) : P b := by
  have := h b.toNat b.toNat_lt
  rwa [UInt8.ofNat_toNat] at this

/-- Both hexadecimal digits of a byte decode to its two halves, and the halves give the byte. -/
theorem hexValue_hexDigit (b : UInt8) :
    hexValue (hexDigit (b / 16)) = some (b / 16) ∧ hexValue (hexDigit (b % 16)) = some (b % 16)
      ∧ b / 16 * 16 + b % 16 = b :=
  forall_uint8 (P := fun b => hexValue (hexDigit (b / 16)) = some (b / 16)
    ∧ hexValue (hexDigit (b % 16)) = some (b % 16) ∧ b / 16 * 16 + b % 16 = b) (by decide +kernel) b

/-- A byte that `hexValue` accepts is the digit of its value, and the value is below 16. -/
theorem hexDigit_of_hexValue (ch v : UInt8) (h : hexValue ch = some v) : v < 16 ∧ hexDigit v = ch := by
  have key := forall_uint8
    (P := fun ch => (hexValue ch).all (fun v => decide (v < 16) && hexDigit v == ch) = true)
    (by decide +kernel) ch
  simpa [h] using key

/-- Two values below 16 are the two halves of the byte they form. -/
theorem halves_of_nibbles (hi lo : UInt8) (hh : hi < 16) (hl : lo < 16) :
    (hi * 16 + lo) / 16 = hi ∧ (hi * 16 + lo) % 16 = lo := by
  have key : ∀ i, i < 16 → ∀ j, j < 16 →
      (UInt8.ofNat i * 16 + UInt8.ofNat j) / 16 = UInt8.ofNat i
        ∧ (UInt8.ofNat i * 16 + UInt8.ofNat j) % 16 = UInt8.ofNat j := by decide +kernel
  have := key hi.toNat (UInt8.lt_iff_toNat_lt.mp hh) lo.toNat (UInt8.lt_iff_toNat_lt.mp hl)
  simpa using this

/-! ## Hexadecimal strings -/

theorem hexEncode_length (c : List UInt8) : (hexEncode c).length = 2 * c.length := by
  induction c with
  | nil => rfl
  | cons b bs ih => simp [hexEncode, ih]; omega

theorem hexDecode_hexEncode (c : List UInt8) : hexDecode (hexEncode c) = some c := by
  induction c with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨h1, h2, h3⟩ := hexValue_hexDigit b
    simp [hexEncode, hexDecode, h1, h2, h3, ih]

theorem hexEncode_of_hexDecode (s c : List UInt8) (h : hexDecode s = some c) : s = hexEncode c := by
  fun_induction hexDecode s generalizing c with
  | case1 => simp_all [hexEncode]
  | case2 => simp at h
  | case3 hc lc rest hi lo bs hbs hlo hhi ih =>
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨hlt, hd⟩ := hexDigit_of_hexValue hc hi hhi
    obtain ⟨llt, ld⟩ := hexDigit_of_hexValue lc lo hlo
    obtain ⟨e1, e2⟩ := halves_of_nibbles hi lo hlt llt
    simp [hexEncode, e1, e2, hd, ld, ih bs hbs]
  | case4 => simp_all

/-! ## Prefixes -/

theorem dropPrefix_append (p b : List UInt8) : dropPrefix p (p ++ b) = some b := by
  induction p with
  | nil => cases b <;> rfl
  | cons x xs ih => simp [dropPrefix, ih]

theorem eq_append_of_dropPrefix (p b rest : List UInt8) (h : dropPrefix p b = some rest) : b = p ++ rest := by
  induction p generalizing b with
  | nil => cases b <;> simp_all [dropPrefix]
  | cons x xs ih =>
    cases b with
    | nil => simp [dropPrefix] at h
    | cons y ys =>
      simp only [dropPrefix] at h
      split at h
      · next hxy => subst hxy; simp [ih ys h]
      · simp at h

/-! ## Bytes and numbers -/

/-- Reading on from a number `acc` already read: `acc` moves up by one byte for every byte
that follows. -/
theorem foldl_bytes (l : List UInt8) (acc : Nat) :
    l.foldl (fun acc x => acc * 256 + x.toNat) acc =
      acc * 256 ^ l.length + l.foldl (fun acc x => acc * 256 + x.toNat) 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (acc * 256 + x.toNat), ih (0 * 256 + x.toNat), Nat.zero_mul, Nat.zero_add,
      Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 256, Nat.add_assoc]

/-- The first byte is the most significant: big-endian. -/
theorem natOfBytes_cons (x : UInt8) (l : List UInt8) :
    natOfBytes (x :: l) = x.toNat * 256 ^ l.length + natOfBytes l := by
  simp only [natOfBytes, List.foldl_cons]
  rw [foldl_bytes l (0 * 256 + x.toNat), Nat.zero_mul, Nat.zero_add]

theorem bytesOfNat_length (len n : Nat) : (bytesOfNat len n).length = len := by
  induction len with
  | zero => rfl
  | succ i ih => simp [bytesOfNat, ih]

/-- The `len` bytes of `n` stand for `n`, reduced to `len` bytes. -/
theorem natOfBytes_bytesOfNat (len n : Nat) : natOfBytes (bytesOfNat len n) = n % 256 ^ len := by
  induction len with
  | zero => simp [bytesOfNat, natOfBytes, Nat.mod_one]
  | succ i ih =>
    have h8 : (UInt8.ofNat (n / 256 ^ i)).toNat = n / 256 ^ i % 256 := by simp
    rw [bytesOfNat, natOfBytes_cons, ih, bytesOfNat_length, h8, Nat.pow_succ 256 i, Nat.mod_mul,
      Nat.add_comm, Nat.mul_comm]

/-- A row of bytes read as a number is below 256 to the power of its length. -/
theorem natOfBytes_lt (l : List UInt8) : natOfBytes l < 256 ^ l.length := by
  induction l with
  | nil => simp [natOfBytes]
  | cons x l ih =>
    have hx := x.toNat_lt
    rw [natOfBytes_cons, List.length_cons, Nat.pow_succ]
    calc x.toNat * 256 ^ l.length + natOfBytes l
        < x.toNat * 256 ^ l.length + 256 ^ l.length := Nat.add_lt_add_left ih _
      _ = (x.toNat + 1) * 256 ^ l.length := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 256 * 256 ^ l.length := Nat.mul_le_mul_right _ (by omega)
      _ = 256 ^ l.length * 256 := Nat.mul_comm _ _

/-! ## Modular exponentiation -/

/-- One step of the loop keeps `acc * b ^ e % m`: the lowest binary digit of `e` goes into `acc`
and the rest of `e` continues with `b` squared. -/
theorem modPow_step (m b e acc : Nat) :
    (if e % 2 = 1 then acc * b % m else acc) * (b * b % m) ^ (e / 2) % m = acc * b ^ e % m := by
  have hsq : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
    rw [← Nat.pow_mod, Nat.pow_mul, Nat.pow_two]
  have he : b ^ e = b ^ (2 * (e / 2)) * b ^ (e % 2) := by
    rw [← Nat.pow_add, Nat.div_add_mod]
  split
  · next h =>
    rw [he, h, Nat.pow_one, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_mod, hsq, ← Nat.mul_mod]
    congr 1
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  · next h =>
    have h0 : e % 2 = 0 := by omega
    rw [he, h0, Nat.pow_zero, Nat.mul_one, Nat.mul_mod, hsq, ← Nat.mul_mod]

/-- With at least `e` steps of fuel and an `acc` already reduced, the loop returns
`acc * b ^ e % m`. -/
theorem modPowLoop_eq (m fuel b e acc : Nat) (hfuel : e ≤ fuel) (hacc : acc % m = acc) :
    modPowLoop m fuel b e acc = acc * b ^ e % m := by
  induction fuel generalizing b e acc with
  | zero =>
    have he : e = 0 := by omega
    simp [modPowLoop, he, hacc]
  | succ fuel ih =>
    unfold modPowLoop
    split
    · next he => simp [he, hacc]
    · next he =>
      rw [ih _ _ _ (by omega) (by split <;> simp [hacc]), modPow_step]

/-- `modPow b e m` is `b ^ e` reduced modulo `m`. -/
theorem modPow_eq (b e m : Nat) : modPow b e m = b ^ e % m := by
  rw [modPow, modPowLoop_eq m e b e (1 % m) (Nat.le_refl e) (Nat.mod_mod 1 m),
    Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.one_mul]

end Checker
