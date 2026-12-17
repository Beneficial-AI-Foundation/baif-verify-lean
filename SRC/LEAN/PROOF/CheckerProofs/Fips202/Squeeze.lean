module

public import PROOF.CheckerProofs.Fips202.StringState

@[expose] public section

namespace CheckerProofs.Fips202

open Spec.SHA3
open Spec (𝔹 bitsToBytes)
open scoped Spec.Notations
open Checker.Keccak (laneBytes)

/-! ## The squeeze: one block, truncated -/

/-- `SPONGE.squeeze` when the output so far is long enough: its first `d` bits. -/
theorem squeeze_of_le {m d : Nat} (f : Vector Bool b → Vector Bool b) (r : Nat) (Z : Vector Bool m)
    (S : Vector Bool b) (hr : 0 < r ∧ r < b) (hd : d ≤ m) :
    SPONGE.squeeze (d := d) f r Z S hr = Trunc d Z hd := by
  rw [SPONGE.squeeze.eq_1, dite_eq_left hd]

/-- `SPONGE.squeeze` when the output so far is too short: one more block, the first `r` bits of the
state, then the permuted state. -/
theorem squeeze_of_lt {m d : Nat} (f : Vector Bool b → Vector Bool b) (r : Nat) (Z : Vector Bool m)
    (S : Vector Bool b) (hr : 0 < r ∧ r < b) (hd : ¬ d ≤ m) :
    SPONGE.squeeze (d := d) f r Z S hr =
      SPONGE.squeeze (d := d) f r (Z ‖ Trunc r S (by omega)) (f S) hr := by
  rw [SPONGE.squeeze.eq_1, dite_eq_right hd]
  rfl

/-- Bit `i < 256` of the squeeze of 256 bits at rate 1088 from nothing is bit `i` of the state, for
every function `f` (the permutation is computed for a next block that is never read).
(Observed while writing it, cause not determined: in the goal `(…)[i] = S[i]`,
`rw [squeeze_of_le …]` and `rw [SPONGE.squeeze.eq_1]` for the second unfolding, `rewrite` with
`Vector.append xs ys = xs ++ ys`, and a `show` of the appended form each reached the maximum
recursion depth; the `exact`, `rewrite [e]` and `simp only` below do not.) -/
theorem squeeze_get (f : Vector Bool b → Vector Bool b) (S : Vector Bool b) (hr : 0 < 1088 ∧ 1088 < b)
    (i : Nat) (hi : i < 256) :
    (SPONGE.squeeze (m := 0) (d := 256) f 1088 #v[] S hr)[i] = S[i]'(by simp only [b]; omega) := by
  have e : SPONGE.squeeze (m := 0) (d := 256) f 1088 #v[] S hr =
      Trunc 256 (#v[] ‖ Trunc 1088 S (by decide)) (by decide) := by
    rw [squeeze_of_lt _ _ _ _ _ (by decide)]
    exact squeeze_of_le _ _ _ _ _ (by decide)
  have ea : ∀ {n m : Nat} (xs : Vector Bool n) (ys : Vector Bool m), Vector.append xs ys = xs ++ ys :=
    fun _ _ => rfl
  rewrite [e]
  simp only [Trunc, Spec.slice, Vector.getElem_ofFn, ea, Vector.getElem_append]
  simp

/-! ## Bytes -/

/-- `bitsToBytes`' sum `Σ_j bit_j · 2^j` over the eight bits of a byte is the byte (all 256 bytes, by
the kernel). The step is written as in `bitsToBytes`, so that it elaborates to the same term. -/
theorem byte_foldl (x : BitVec 8) :
    Fin.foldl 8 (fun (acc : Spec.Byte) (j : Fin 8) => acc + (x.getLsbD j.val).toNat * (2 ^ j.val)) 0 = x := by
  revert x
  decide +kernel

/-- Byte `i` of `bitsToBytes v` is the byte whose bit `j` is bit `8i + j` of `v`. -/
theorem bitsToBytes_get {ℓ : Nat} (v : Vector Bool (8 * ℓ)) (i : Nat) (hi : i < ℓ) (x : BitVec 8)
    (hx : ∀ (j : Nat) (hj : j < 8), v[8 * i + j]'(by omega) = x.getLsbD j) :
    (bitsToBytes v)[i] = x := by
  simp only [bitsToBytes, Vector.getElem_ofFn]
  have e : (fun (acc : Spec.Byte) (j : Fin 8) => acc + (v[8 * i + j.val]'(by omega)).toNat * (2 ^ j.val)) =
      (fun (acc : Spec.Byte) (j : Fin 8) => acc + (x.getLsbD j.val).toNat * (2 ^ j.val)) := by
    funext acc j
    rw [hx j.val j.isLt]
  rw [e]
  exact byte_foldl x

/-- Bit `j` of byte `k` of `laneBytes w` is bit `8k + j` of `w`. -/
theorem laneBytes_getLsbD (w : UInt64) (k j : Nat) (hk : k < 8) (hj : j < 8) :
    ((laneBytes w)[k]'(by simp only [laneBytes, List.length_cons, List.length_nil]; omega)).toBitVec.getLsbD j =
      w.toBitVec.getLsbD (8 * k + j) := by
  match k, hk with
  | 0, _ => simp [laneBytes, hj]
  | 1, _ => simp [laneBytes, hj]
  | 2, _ => simp [laneBytes, hj]
  | 3, _ => simp [laneBytes, hj]
  | 4, _ => simp [laneBytes, hj]
  | 5, _ => simp [laneBytes, hj]
  | 6, _ => simp [laneBytes, hj]
  | 7, _ => simp [laneBytes, hj]

/-! ## Our output lanes -/

/-- Our output lane `X < 4`: lane `(X, 0)`. -/
def outLane (s : Checker.Keccak.State) : Nat → UInt64
  | 0 => s.a00
  | 1 => s.a10
  | 2 => s.a20
  | _ => s.a30

theorem toSpec_outLane (s : Checker.Keccak.State) (X : Nat) (hX : X < 4) :
    ((toSpec s)[X]'(by omega))[0] = toLane (outLane s X) := by
  match X, hX with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- Byte `n < 32` of the specification's output is byte `n % 8` of our lane `(n / 8, 0)`. -/
theorem squeeze_byte (s : Checker.Keccak.State) (hr : 0 < 1088 ∧ 1088 < b) (n : Nat) (hn : n < 32) :
    (bitsToBytes (SPONGE.squeeze (m := 0) (d := 256) KECCAK_f 1088 #v[] (stateToString (toSpec s)) hr)
      : 𝔹 32)[n] =
      ((laneBytes (outLane s (n / 8)))[n % 8]'(by
        simp only [laneBytes, List.length_cons, List.length_nil]; omega)).toBitVec := by
  refine bitsToBytes_get _ n hn _ ?_
  intro j hj
  rw [squeeze_get _ _ _ _ (by omega), stateToString_get _ _ (by omega)]
  have e1 : (8 * n + j) / 64 % 5 = n / 8 := by omega
  have e2 : (8 * n + j) / 64 / 5 = 0 := by omega
  have e3 : (8 * n + j) % 64 = 8 * (n % 8) + j := by omega
  simp only [e1, e2, e3, toSpec_outLane s (n / 8) (by omega)]
  rw [getElem_toLane _ _ (by omega), laneBytes_getLsbD _ _ _ (by omega) hj]

/-- B10, the fixed statement of `Statements.lean`. -/
theorem squeeze_spec : SqueezeStatement := by
  intro s
  apply List.ext_getElem
  · simp only [List.length_append, laneBytes, List.length_cons, List.length_nil, List.length_map,
      Vector.length_toList]
  · intro n h1 h2
    have hn : n < 32 := by
      simp only [List.length_map, Vector.length_toList] at h2
      exact h2
    simp only [List.getElem_map, Vector.getElem_toList, squeeze_byte s _ n hn, UInt8.ofBitVec_toBitVec]
    clear h2
    match n, hn with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | 6, _ => rfl
    | 7, _ => rfl
    | 8, _ => rfl
    | 9, _ => rfl
    | 10, _ => rfl
    | 11, _ => rfl
    | 12, _ => rfl
    | 13, _ => rfl
    | 14, _ => rfl
    | 15, _ => rfl
    | 16, _ => rfl
    | 17, _ => rfl
    | 18, _ => rfl
    | 19, _ => rfl
    | 20, _ => rfl
    | 21, _ => rfl
    | 22, _ => rfl
    | 23, _ => rfl
    | 24, _ => rfl
    | 25, _ => rfl
    | 26, _ => rfl
    | 27, _ => rfl
    | 28, _ => rfl
    | 29, _ => rfl
    | 30, _ => rfl
    | 31, _ => rfl
    | _ + 32, h => exact absurd h (by omega)

end CheckerProofs.Fips202
