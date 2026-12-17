module

public import Checker.ChainRequirements
import all Checker.ChainRequirements

public section

namespace Checker.CommandExamples

open Checker ChainRequirements
open Checker.ChainRequirements.Spec (Value Chars Piece StrLit Members Items Ws)

/- The kernel's implementation of byte indexing walks a list. Reading a
large object afresh at every field can exhaust memory during reduction.
Supply a derivation in the contract's JSON grammar instead. The kernel
checks the bytes of this derivation against the original file, then the
reader and evidence theorems give the two equalities used in the run. -/
private structure Lit where
  bytes : List UInt8
  cs : List Nat
  valid : StrLit bytes cs

private def allowed (x : UInt8) : Bool :=
  32 ≤ x && x < 128 && x != 34 && x != 92

private theorem chars_ok (xs : List UInt8) (h : xs.all allowed = true) :
    Chars xs (xs.map UInt8.toNat) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ⟨ha, hb, hc, hd⟩ : 32 ≤ x.toNat ∧ x.toNat < 128 ∧ x.toNat ≠ 34 ∧ x.toNat ≠ 92 := by
      have hp := h.1
      simp only [allowed, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hp
      exact ⟨hp.1.1.1, hp.1.1.2, fun he => hp.1.2 (UInt8.toNat_inj.mp he),
        fun he => hp.2 (UInt8.toNat_inj.mp he)⟩
    have piece : Piece [x] x.toNat := by
      have p := Piece.raw x.toNat (by unfold Spec.CodePoint; omega) ha hc hd
      simpa [Spec.utf8, hb] using p
    refine Chars.cons [x] xs _ _ piece (ih h.2) ?_
    rintro ⟨_, _, _, _, _, he, _⟩
    exact hd (congrArg UInt8.toNat (List.cons.inj he).1)

private def lit (xs : List UInt8) (h : xs.all allowed = true) : Lit :=
  ⟨34 :: xs ++ [34], xs.map UInt8.toNat, xs, rfl, chars_ok xs h⟩

private structure Cert (d : Nat) where
  bytes : List UInt8
  val : Spec.Json
  valid : Value d bytes val

private structure Fields (d : Nat) where
  bytes : List UInt8
  kvs : List (List Nat × Spec.Json)
  valid : Members d bytes kvs

private theorem blank : Ws [] := by simp [Ws]
private theorem space : Ws [32] := by simp [Ws, Spec.isWs]

private def lastField {d} (w : List UInt8) (hw : Ws w) (k : Lit) (v : Cert d) : Fields d :=
  ⟨_, _, Members.one d w _ [] [32] _ [] _ _ hw k.valid blank space v.valid blank⟩

private def field {d} (w : List UInt8) (hw : Ws w) (k : Lit) (v : Cert d) (f : Fields d) :
    Fields d :=
  ⟨_, _, Members.cons d w _ [] [32] _ [] _ _ _ _ hw k.valid blank space v.valid blank f.valid⟩

private def obj {d} (f : Fields d) : Cert (d + 1) :=
  ⟨_, _, Value.obj d _ _ f.valid⟩
private def str {d} (l : Lit) : Cert d :=
  ⟨_, _, Value.str d _ _ l.valid⟩
private def nilValue {d} : Cert d := ⟨_, _, Value.null d⟩
private def noItems {d} : Cert (d + 1) := ⟨_, _, Value.emptyArr d [] blank⟩
private def singleton {d} (v : Cert d) : Cert (d + 1) :=
  ⟨_, _, Value.arr d _ _ (Items.one d [] _ [] _ blank v.valid blank)⟩

private theorem accepted (c : Cert (jsonDepth .file)) (b : ByteArray)
    (same : (c.bytes == b.data.toList) = true)
    (clean : c.bytes.all (· != 237) = true)
    (ok : (Spec.evidenceOf c.val).isSome = true) :
    ∃ j, scanJson .file b = some j ∧
      validateEvidence j = .ok ((Spec.evidenceOf c.val).get ok) := by
  have t : Spec.Text .file b.toList c.val := by
    refine ⟨[], [], c.bytes, [], ?_, Or.inl rfl, blank, blank, c.valid, ?_⟩
    · rw [Spec.reader_list, ← eq_of_beq same]
      simp
    · intro _ l x r he
      have hm : 237 ∈ c.bytes := by rw [he]; simp
      have := List.all_eq_true.mp clean 237 hm
      contradiction
  obtain ⟨j, h⟩ := (Spec.scanJson_spec _ _).mpr ⟨_, t⟩
  obtain ⟨_, _, _, v, tv, hj⟩ := Spec.scanJson_slice h
  obtain rfl := text_unique tv t
  exact ⟨j, h, ((evidence_spec hj).1 _).mpr (Option.some_get ok).symm⟩

/- Reduce each shape of invocation only as far as the two file equalities.
The rest of the actual command is computed by the kernel. -/
private def finishRun (next : State × Action) (rest : List Event) : Option Ending :=
  runFrom next.1 next.2 rest

private theorem plainRun {i : Inputs} {b : ByteArray} {j : JsonDoc} {e : Evidence}
    {p url : List UInt8} {lo hi : Nat}
    (ha : parseArgs i.argv = .args ⟨p, url, none, none, none, lo, hi⟩)
    (hs : scanJson .file b = some j) (hv : validateEvidence j = .ok e) (rest : List Event) :
    run i (.file (.bytes b) :: rest) =
    finishRun (beginVerify i ⟨p, url, none, none, none, lo, hi⟩ e none none) rest := by
  simp only [run, start, ha, runFrom, step, hs, afterEvidence, afterDocument,
    validateThen, hv, finishRun]

private theorem pdfRun {i : Inputs} {b : ByteArray} {j : JsonDoc} {e : Evidence}
    {p url pdf : List UInt8} {lo hi : Nat}
    (ha : parseArgs i.argv = .args ⟨p, url, some pdf, none, none, lo, hi⟩)
    (hs : scanJson .file b = some j) (hv : validateEvidence j = .ok e)
    (hp : pdf ≠ []) (dg : List UInt8) (rest : List Event) :
    run i (.file (.bytes b) :: .digest (.digest dg) :: rest) =
    finishRun (beginVerify i ⟨p, url, some pdf, none, none, lo, hi⟩ e
      (some ⟨.pdf, dg⟩) none) rest := by
  simp only [run, start, ha, runFrom, step, hs, afterEvidence, afterDocument,
    validateThen, hv, finishRun, hp, ↓reduceIte]

private theorem digestRun {i : Inputs} {b : ByteArray} {j : JsonDoc} {e : Evidence}
    {p url text dg : List UInt8} {lo hi : Nat}
    (ha : parseArgs i.argv = .args ⟨p, url, none, some text, none, lo, hi⟩)
    (hs : scanJson .file b = some j) (hv : validateEvidence j = .ok e)
    (hp : text ≠ []) (hd : digestOfText text = some dg) (rest : List Event) :
    run i (.file (.bytes b) :: rest) =
    finishRun (beginVerify i ⟨p, url, none, some text, none, lo, hi⟩ e
      (some ⟨.digest, dg⟩) none) rest := by
  simp only [run, start, ha, runFrom, step, hs, afterEvidence, afterDocument,
    validateThen, hv, finishRun, hp, hd, ↓reduceIte]

private def withSigners (i : Inputs) (a : Args) (e : Evidence) (sb : ByteArray) : State × Action :=
  match scanJson .file sb with
  | none => finishWith i (.refused .signersFile)
  | some js =>
    if js.isNull then finishWith i (.usage nullSigners) else
    match e.transaction with
    | none => beginVerify i a e none none
    | some t =>
      match signerStarts js e.network.chainId t.sender with
      | .error why => finishWith i (.refused why)
      | .ok st => beginVerify i a e none st

private theorem signersRun {i : Inputs} {b : ByteArray} {j : JsonDoc} {e : Evidence}
    {p url path : List UInt8} {lo hi : Nat}
    (ha : parseArgs i.argv = .args ⟨p, url, none, none, some path, lo, hi⟩)
    (hs : scanJson .file b = some j) (hv : validateEvidence j = .ok e)
    (hp : path ≠ []) (sb : ByteArray) (rest : List Event) :
    run i (.file (.bytes b) :: .file (.bytes sb) :: rest) =
    finishRun (withSigners i ⟨p, url, none, none, some path, lo, hi⟩ e sb) rest := by
  cases h : scanJson .file sb <;> cases ht : e.transaction <;>
    simp only [run, start, ha, runFrom, step, hs, afterEvidence, afterDocument,
      validateThen, hv, finishRun, hp, ↓reduceIte, withSigners, h, ht]
  rfl

private def finished : Action → Bool
  | .finish _ => true
  | _ => false

private theorem replayRun {i : Inputs} {b : ByteArray} {j : JsonDoc} {e : Evidence}
    {p url : List UInt8} {lo hi : Nat}
    (ha : parseArgs i.argv = .args ⟨p, url, none, none, none, lo, hi⟩)
    (hs : scanJson .file b = some j) (hv : validateEvidence j = .ok e)
    (hf : finished (beginVerify i ⟨p, url, none, none, none, lo, hi⟩ e none none).2 = true) :
    Replay.result ⟨i, [(p, b)], []⟩ =
      match (beginVerify i ⟨p, url, none, none, none, lo, hi⟩ e none none).2 with
      | .finish result =>
        let printed := render result
        [[1], Rlp.natBytes printed.exit, printed.stdout, printed.stderr, 1 :: p]
      | _ => [] := by
  cases he : (beginVerify i ⟨p, url, none, none, none, lo, hi⟩ e none none).2 <;>
    rw [he] at hf <;> try contradiction
  simp [Replay.result, Replay.events, start, ha, Replay.eventsLoop, Replay.fileAt, step,
    hs, afterEvidence, afterDocument, validateThen, hv, he, run, runFrom, trace,
    traceFrom, traceAcc, Replay.actionField]

end Checker.CommandExamples
