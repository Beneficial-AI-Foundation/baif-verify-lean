module

prelude
public import Init.Data.List.Basic
public import Init.Data.UInt.Basic
public import Init.Data.ByteArray.Basic
public import CODE.Checker.Api
public import CODE.Checker.Frame
public import CODE.Checker.Rlp
public import CODE.Checker.Rpc
public import CODE.Checker.Report
public import CODE.Checker.Sha256Stream
public import CODE.Checker.CurlArgs
public import CODE.Checker.Run

@[expose] public section

namespace Checker.Replay

/-- A recorded run: the inputs, the files by path (the first entry for a path is the one read),
and for each question in the order asked curl's exit code and its output. -/
structure Script where
  inputs : Inputs
  files : List (List UInt8 × ByteArray)
  answers : List (Nat × ByteArray)

/-- The bytes of the file at `path`: the first entry with that path, or `none`. -/
def fileAt (path : List UInt8) : List (List UInt8 × ByteArray) → Option ByteArray
  | [] => none
  | (p, b) :: rest => if p = path then some b else fileAt path rest

/-- The digest the native shell reports for a file: `Sha256Stream` over the file in one chunk
(the shell reads chunks of 64 KiB; X19 says the digest is the same). -/
def digestOf (b : ByteArray) : List UInt8 := (Sha256Stream.init.update b).final

/-- The events that answer the actions from the state `s` and its action, put after `acc` (held
in reverse order): a file or a digest by path, a question by the next recorded answer. They stop
at an ending, when the answers run out at a question, or when `fuel` runs out. -/
def eventsLoop (files : List (List UInt8 × ByteArray)) (seen : ProviderView.View) :
    (fuel : Nat) → State → Action → List (Nat × ByteArray) → List Event → List Event
  | 0, _, _, _, acc => acc.reverse
  | _ + 1, _, .finish _, _, acc => acc.reverse
  | fuel + 1, s, .readFile p, ans, acc =>
    let ev := Event.file (match fileAt p files with
      | some b => .bytes b
      | none => .failed)
    let next := step s ev
    eventsLoop files seen fuel next.1 next.2 ans (ev :: acc)
  | fuel + 1, s, .hashFile p, ans, acc =>
    let ev := Event.digest (match fileAt p files with
      | some b => .digest (digestOf b)
      | none => .failed)
    let next := step s ev
    eventsLoop files seen fuel next.1 next.2 ans (ev :: acc)
  | _ + 1, _, .ask _ _, [], acc => acc.reverse
  | fuel + 1, s, .ask _ q, (code, out) :: ans, acc =>
    let checked := ProviderView.checkSiblings seen s q (httpAnswer (CurlArgs.replyOf code out))
    let ev := Event.answer checked.2
    let next := step s ev
    eventsLoop files checked.1 fuel next.1 next.2 ans (ev :: acc)

/-- The events of a script's run. The fuel is one step for each answer and each file, and 8 more:
the command reads at most three files (the evidence, the PDF, the signers file). -/
def events (sc : Script) : List Event :=
  eventsLoop sc.files ([], []) (sc.answers.length + sc.files.length + 8) (start sc.inputs).1
    (start sc.inputs).2 sc.answers []

/-- The action that waits after the events: the fold of `runFrom`, which gives its action
instead of its ending. -/
def after : State → Action → List Event → Action
  | _, .finish e, _ => .finish e
  | _, .readFile p, [] => .readFile p
  | _, .hashFile p, [] => .hashFile p
  | _, .ask u q, [] => .ask u q
  | s, .readFile _, ev :: evs => after (step s ev).1 (step s ev).2 evs
  | s, .hashFile _, ev :: evs => after (step s ev).1 (step s ev).2 evs
  | s, .ask _ _, ev :: evs => after (step s ev).1 (step s ev).2 evs

/-- An action as one field of the answer. -/
def actionField : Action → List UInt8
  | .readFile p => 1 :: p
  | .hashFile p => 2 :: p
  | .ask _ q => 3 :: requestBody q
  | .finish _ => [4]

/-- The fields of the answer for a script (see the top of this file). -/
def result (sc : Script) : List (List UInt8) :=
  let evs := events sc
  let acts := (trace sc.inputs evs).map (fun ae => actionField ae.1)
  match run sc.inputs evs with
  | some e =>
    let r := render e
    [1] :: Rlp.natBytes r.exit :: r.stdout :: r.stderr :: acts
  | none =>
    [0] :: [] :: [] :: [] ::
      (acts ++ [actionField (after (start sc.inputs).1 (start sc.inputs).2 evs)])

/-- The first `n` fields, after `acc` (held in reverse order), and the fields after them; `none`
if there are fewer. -/
def takeFields : (n : Nat) → List (List UInt8) → List (List UInt8) →
    Option (List (List UInt8) × List (List UInt8))
  | 0, rest, acc => some (acc.reverse, rest)
  | _ + 1, [], _ => none
  | n + 1, f :: rest, acc => takeFields n rest (f :: acc)

/-- The files of a script: fields in pairs of a path and the bytes, after `acc` (in reverse). -/
def pairsOf : List (List UInt8) → List (List UInt8 × ByteArray) →
    Option (List (List UInt8 × ByteArray))
  | [], acc => some acc.reverse
  | [_], _ => none
  | p :: c :: rest, acc => pairsOf rest ((p, ByteArray.mk c.toArray) :: acc)

/-- The answers of a script: each field is curl's exit code (one byte) and its output; an empty
field is malformed. -/
def answersOf : List (List UInt8) → List (Nat × ByteArray) → Option (List (Nat × ByteArray))
  | [], acc => some acc.reverse
  | [] :: _, _ => none
  | (c :: out) :: rest, acc => answersOf rest ((c.toNat, ByteArray.mk out.toArray) :: acc)

/-- The script in the fields of selector 13, or `none` if they are malformed. -/
def scriptOf : List (List UInt8) → Option Script
  | nowField :: argcField :: rest =>
    match Rlp.natOf nowField, Rlp.natOf argcField with
    | some now, some argc =>
      match takeFields argc rest [] with
      | some (argv, nfilesField :: rest) =>
        match Rlp.natOf nfilesField with
        | some nfiles =>
          match takeFields (2 * nfiles) rest [] with
          | some (fileFields, answerFields) =>
            match pairsOf fileFields [], answersOf answerFields [] with
            | some files, some answers => some { inputs := { argv, now }, files, answers }
            | _, _ => none
          | none => none
        | none => none
      | _ => none
    | _, _ => none
  | _ => none

/-- The four bytes of a field's length, the most significant first (as `Checker.lengthBytes` in
Checker/Entry.lean, which this module cannot import). -/
def lengthBytes (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n / 16777216), UInt8.ofNat (n / 65536), UInt8.ofNat (n / 256), UInt8.ofNat n]

/-- The fields `fs` written after the pieces in `pieces` (held the last first): for each field
its length in four bytes, then the field. A loop. -/
def writeLoop : List (List UInt8) → List (List UInt8) → List UInt8
  | [], pieces => joinPieces pieces []
  | f :: fs, pieces => writeLoop fs (f :: lengthBytes f.length :: pieces)

/-- The answer to a replay with these fields: status 0 and the fields of `result`, or `[1]` when
the fields are malformed. -/
def answer (fields : List (List UInt8)) : List UInt8 :=
  match scriptOf fields with
  | some sc => 0 :: writeLoop (result sc) []
  | none => [1]

end Checker.Replay
