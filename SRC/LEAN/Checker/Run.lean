module

prelude
public import Init.Data.List.Basic
public import Init.Data.UInt.Basic
public import Init.Data.ByteArray.Basic
public import Checker.Types
public import Checker.Api
public import Checker.Json
public import Checker.Rpc
public import Checker.Evidence
public import Checker.Cli
public import Checker.Report
public import Checker.Verify
public import Checker.Sha256Stream

@[expose] public section

namespace Checker

/-! ## Checking the provider before giving an answer to the machine

Keep facts for this run only. Both the native shell and replay use checkedAnswer.
A search can read 14,401 full blocks. Keep packed transaction hashes and
their digest. Never hold the slices of a previous reply. -/
namespace ProviderView

open Chain

abbrev Hash := List UInt8
abbrev Header := Hash × Nat × Hash
abbrev InclusionFacts := Nat × Hash × Nat × Nat × Nat × Nat

inductive Observation where
  | block (height : Nat) (header : Option Header) (fee : Option Nat) (finalized : Bool)
      (positions : Option ByteArray)
  | receipt (tx : Hash) (facts : Option InclusionFacts)

/-- SHA-256 over the concatenated hashes, in block order, for either RPC form. -/
def txDigest (full : Bool) (xs : List JsonDoc) : Hash :=
  let stream := xs.foldl (fun (s : Sha256Stream) x =>
    let h := if full then hash32At x kHash else hash32 x
    s.update (ByteArray.mk (h.getD []).toArray)) Sha256Stream.init
  stream.final

/-- Keep just 32 bytes per transaction for a later receipt lookup. A full
search can encounter a replacement hash before it knows to ask for it. -/
def packed (full : Bool) (xs : List JsonDoc) : ByteArray :=
  xs.foldl (fun bytes x =>
    let h := if full then hash32At x kHash else hash32 x
    (h.getD []).foldl ByteArray.push bytes) ByteArray.empty

def blockFact (tag : BlockTag) (full : Bool) (d : JsonDoc) (n : Nat) (h : Hash)
    (ts : Nat) (xs : List JsonDoc) : Observation :=
  .block n (some (h, ts, txDigest full xs)) (quantityAt d kBaseFeePerGas)
    (match tag with | .finalized => true | _ => false) (some (packed full xs))

/-- An absent numbered block or receipt counts as an observation too. The ordinary
shape checks handle malformed answers and the absence of a finalized head. -/
def observe (q : Question) (d : JsonDoc) : Option Observation :=
  match q with
  | .receipt tx =>
    match readReceipt d with
    | .ok r => some (.receipt tx (some (r.blockNumber, r.blockHash, r.transactionIndex, r.status,
        (quantityAt d kGasUsed).getD 0, (quantityAt d kEffectiveGasPrice).getD 0)))
    | .absent => some (.receipt tx none)
    | .malformed => none
  | .block tag full =>
    if d.isNull then
      match tag with
      | .num n => some (.block n none none false none)
      | .finalized => none
    else if full then
      match readFullBlock d with
      | .ok b => some (blockFact tag true d b.number b.hash b.timestamp b.transactions)
      | _ => none
    else
      match readBlock d with
      | .ok b => some (blockFact tag false d b.number b.hash b.timestamp b.transactions)
      | _ => none
  | _ => none

/-- Compare the identifiers in the result with the actual question. -/
def answers (q : Question) (d : JsonDoc) : Bool :=
  if d.isNull then true else
  match q with
  | .receipt tx => (hash32At d kTransactionHash).all (· == tx)
  | .block (.num n) _ => (quantityAt d kNumber).all (· == n)
  | _ => true

def location : Observation → Option (Nat × Hash)
  | .block n (some (h, _, _)) _ _ _ => some (n, h)
  | .receipt _ (some (n, h, _)) => some (n, h)
  | _ => none

def agrees (old new : Observation) : Bool :=
  let heightOk := match location old, location new with
    | some (n, h), some (m, k) => h != k || n == m
    | _, _ => true
  heightOk && match old, new with
    | .receipt h x, .receipt k y => h != k || x == y
    | .block n x fee f _, .block m y cost g _ =>
      (!(f && g) || n ≤ m + 1) &&
        (n != m || (x == y && (fee.isNone || cost.isNone || fee == cost)))
    | _, _ => true

/-- A transaction must not appear at a second position, including in a
different block. Compare only whole hashes. Count down in a loop. -/
def slotsAgree (xs : ByteArray) (tx : Hash) (allowed : Option Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    ((allowed == some j) || (xs.extract (32 * j) (32 * j + 32)).data.toList != tx) &&
      slotsAgree xs tx allowed j

/-- A receipt names a transaction at a specific index in one block hash.
Check either order of reads. Two receipts cannot name different transactions
at one index of the same block. An orphan can have a different block hash. -/
def includesReceipt (q : Question) (d : JsonDoc) : Observation → Observation → Bool
  | .receipt tx (some (_, h, i, _)), .block _ (some (k, _, _)) _ _ pos =>
    pos.all (fun xs => slotsAgree xs tx (if h = k then some i else none) (xs.size / 32)) &&
    (h != k || match q with
      | .block _ false => match readBlock d with
        | .ok b => b.txAt i == some tx
        | _ => false
      | .block _ true => match readFullBlock d with
        | .ok b => (b.transactions[i]?).bind (hash32At · kHash) == some tx
        | _ => false
      | _ => false)
  | .block _ (some (h, _, _)) _ _ (some xs), .receipt tx (some (_, k, i, _)) =>
    slotsAgree xs tx (if h = k then some i else none) (xs.size / 32) &&
      (h != k || (32 * i + 32 ≤ xs.size && (xs.extract (32 * i) (32 * i + 32)).data.toList == tx))
  | .receipt tx (some (_, h, i, _)), .receipt ty (some (_, k, j, _)) =>
    h != k || i != j || tx == ty
  | _, _ => true

abbrev History := List Observation

def hasReceipt (seen : History) : Bool :=
  seen.any (fun old => match old with
    | .receipt _ (some _) => true
    | _ => false)

/-- All receipt questions in a check are for the same sender and nonce.
A missing receipt alone can mean pruning. When considering a replacement,
the missing attempt cannot also be listed on the chain. Check earlier
blocks when a receipt arrives, and later blocks as they arrive. -/
def otherAttempt (seen : History) (received : Bool) : Observation → Observation → Bool
  | .receipt tx none, .receipt _ (some _) =>
    seen.all (fun old => match old with
      | .block _ _ _ _ (some xs) => slotsAgree xs tx none (xs.size / 32)
      | _ => true)
  | .receipt tx none, .block _ _ _ _ (some xs) =>
    !received || slotsAgree xs tx none (xs.size / 32)
  | _, _ => true

/-- The result must answer the question and agree with every earlier observation.
A conflict goes down the same path as an unusable reply (R9a). -/
def checkedAnswer (seen : History) (q : Question) (a : Answer) : History × Answer :=
  match a with
  | .result d =>
    if answers q d then
      match observe q d with
      | none => (seen, a)
      | some x =>
        let received := hasReceipt seen
        if seen.all (fun old => agrees old x && includesReceipt q d old x && otherAttempt seen received old x)
        then (x :: seen, a) else (seen, .unreachable)
    else (seen, .unreachable)
  | _ => (seen, a)

end ProviderView

/-- What the shell got when it read a file: its bytes, or a failure (any error that `open` or the
read raises: missing, no permission, a folder, ...). -/
inductive FileRead where
  | failed
  | bytes (b : ByteArray)

/-- What the shell got when it hashed the `--pdf` file in chunks: the SHA-256 of its bytes, or a
failure. -/
inductive DigestRead where
  | failed
  | digest (d : List UInt8)

/-- What the shell reports back for the last action. -/
inductive Event where
  | file (r : FileRead)
  | digest (r : DigestRead)
  | answer (a : Answer)

/-- What the shell must do next: read a file whole (the evidence, the signers), hash a file (the
PDF), ask the provider at `rpc` a question, or end. `rpc` is the `--rpc` value as given; the
core reads it only through `rpcClass` (an `ask` is made only for the class `ask`), and it reaches
no ending otherwise (requirement X11). -/
inductive Action where
  | readFile (path : List UInt8)
  | hashFile (path : List UInt8)
  | ask (rpc : List UInt8) (q : Question)
  | finish (e : Ending)

/-- What the shell gives at the start: the arguments (without the program name), each as the
bytes the process received, and the moment, in microseconds since 1970 (UTC), that verify takes
as `now`. -/
structure Inputs where
  argv : List (List UInt8)
  now : Moment

/-- Where the command stands, each waiting for the event that answers its last action:
  - `evidence a`: the evidence file's bytes (`a` the parsed arguments);
  - `pdf a j`: the `--pdf` file's digest (`j` the scanned evidence);
  - `signers a j doc`: the signers file's bytes (`doc` the document verify will get);
  - `verify rpc e v`: an answer to verify's last question, asked at the `--rpc` value `rpc`, for the
    evidence `e` (`v` verify's state; the class of `rpc` was `ask` when the first question was due);
  - `ended`: after the ending (no event is read there). -/
inductive Phase where
  | evidence (a : Args)
  | pdf (a : Args) (j : JsonDoc)
  | signers (a : Args) (j : JsonDoc) (doc : Option Document)
  | verify (rpc : List UInt8) (e : Evidence) (v : VerifyState)
  | ended

/-- The state between two steps: the inputs and where the command stands. It is first order, and
keeps no answer it has consumed: verify's state keeps only facts (Checker/Verify.lean). -/
structure State where
  inputs : Inputs
  phase : Phase

namespace ProviderView

/-- Remember the signed siblings that location did not need to ask about.
They have the same sender and nonce as the candidate it found. -/
abbrev View := History × List Hash

def skipped (s : State) (a : Answer) : List Hash :=
  match s.phase, a with
  | .verify _ _ v, .result d =>
    match v.stage with
    | .locate _ l =>
      match l.stage with
      | .byBlock c rest r =>
        match Chain.readBlock d with
        | .ok b => if b.hash = r.blockHash ∧ b.txAt r.transactionIndex = some c.hash
          then rest.map Chain.Cand.hash else []
        | _ => []
      | _ => []
    | _ => []
  | _, _ => []

/-- Check previous listings too when the list of excluded hashes first becomes known.
Location by receipt ends before the full search, so this list is empty on long searches. -/
def checkSiblings (view : View) (s : State) (q : Question) (a : Answer) : View × Answer :=
  let pair := checkedAnswer view.1 q a
  let excluded := skipped s pair.2 ++ view.2
  if excluded.all (fun tx => pair.1.all (fun old => match old with
    | .block _ _ _ _ (some xs) => slotsAgree xs tx none (xs.size / 32)
    | _ => true))
  then ((pair.1, excluded), pair.2) else (view, .unreachable)

end ProviderView

/-- The ending after verify's result (independent.py:181-194): the result, unless the Python would
print it and then raise `KeyError` at :190 (`Ending.printsThenRefuses`, DIS-23). -/
def resultEnding (e : Evidence) (r : Report) : Ending :=
  if Ending.printsThenRefuses e r = true then .refused .blockNumberKey else .result e r

/-- An ending, from wherever the command stood. -/
def finishWith (i : Inputs) (en : Ending) : State × Action := (⟨i, .ended⟩, .finish en)

/-- What the command does with verify's move: ask its question at `rpc`, or end. -/
def verifyMove (i : Inputs) (rpc : List UInt8) (e : Evidence) : Move VerifyState Report → State × Action
  | .ask q v => (⟨i, .verify rpc e v⟩, .ask rpc q)
  | .done r _ => finishWith i (resultEnding e r)
  | .refused why _ => finishWith i (.refused why)

/-- Verify's first move (independent.py:176). An ending comes as it is; when the first question is
due, the `--rpc` value is read, once (`rpcClass`, transport.py:101-116): the class `ask` asks it;
the class `unreachable` answers it `unreachable` without asking (httpx raises before any
connection), and verify always ends on that one answer (identity's first answer, a provider
failure); the class `refuse` is refused (`rpc_url`). -/
def beginVerify (i : Inputs) (a : Args) (e : Evidence) (doc : Option Document) (st : Option (List StatedTime)) :
    State × Action :=
  match verifyStart e doc st a.back a.ahead i.now with
  | .ask q v =>
    match rpcClass a.rpc with
    | .ask => (⟨i, .verify a.rpc e v⟩, .ask a.rpc q)
    | .unreachable =>
      match verifyStep v .unreachable with
      | .done r _ => finishWith i (resultEnding e r)
      | .refused why _ => finishWith i (.refused why)
      | .ask _ _ => finishWith i (.refused .rpcUrl)  -- not reached: identity's first answer ends it
    | .refuse => finishWith i (.refused .rpcUrl)
  | .done r _ => finishWith i (resultEnding e r)
  | .refused why _ => finishWith i (.refused why)

/-- Once every file is read (independent.py:176-180, 89): the evidence validated (else not
evidence, with the first error's location); the signer history read when a signers file was given
and the evidence has a transaction (refused where `_signer_starts` raises), else none; then
verify. -/
def validateThen (i : Inputs) (a : Args) (j : JsonDoc) (doc : Option Document) (sj : Option JsonDoc) :
    State × Action :=
  match validateEvidence j with
  | .error loc => finishWith i (.notEvidence loc)
  | .ok e =>
    match sj, e.transaction with
    | some js, some t =>
      match signerStarts js e.network.chainId t.sender with
      | .error why => finishWith i (.refused why)
      | .ok st => beginVerify i a e doc st
    | _, _ => beginVerify i a e doc none

def emptySigners : List UInt8 := [45, 45, 115, 105, 103, 110, 101, 114, 115, 32, 110, 101, 101, 100, 115, 32, 97, 32, 102, 105, 108, 101, 32, 110, 97, 109, 101, 46, 32, 84, 104, 101, 32, 110, 97, 109, 101, 32, 105, 115, 32, 101, 109, 112, 116, 121, 46]

def nullSigners : List UInt8 := [45, 45, 115, 105, 103, 110, 101, 114, 115, 32, 110, 101, 101, 100, 115, 32, 97, 32, 115, 105, 103, 110, 101, 114, 32, 104, 105, 115, 116, 111, 114, 121, 46, 32, 84, 104, 101, 32, 102, 105, 108, 101, 32, 99, 111, 110, 116, 97, 105, 110, 115, 32, 110, 117, 108, 108, 46]

/-- After the document (independent.py:172-174): a non-empty `--signers` is read; an empty name is an error. -/
def afterDocument (i : Inputs) (a : Args) (j : JsonDoc) (doc : Option Document) : State × Action :=
  match a.signers with
  | some p => if p = [] then finishWith i (.usage emptySigners) else (⟨i, .signers a j doc⟩, .readFile p)
  | none => validateThen i a j doc none

/-- Hash a supplied PDF or read the given digest after strip and lower case,
as in Python. Only omitting both gives no document. -/
def afterEvidence (i : Inputs) (a : Args) (j : JsonDoc) : State × Action :=
  let noPdf : State × Action :=
    match a.sha256 with
    | some t =>
      match digestOfText t with
      | some dg => afterDocument i a j (some ⟨.digest, dg⟩)
      | none => finishWith i (.refused .sha256Text)
    | none => afterDocument i a j none
  match a.pdf with
  | some p => (⟨i, .pdf a j⟩, .hashFile p)
  | none => noPdf

/-- The first action, before any event (independent.py:160-164): argparse and the range check
(`parseArgs`): help or a usage error ends the run; else the evidence file is read. -/
def start (i : Inputs) : State × Action :=
  match parseArgs i.argv with
  | .usage m => finishWith i (.usage m)
  | .help => finishWith i .help
  | .args a => (⟨i, .evidence a⟩, .readFile a.evidence)

/-- The next action, given the event that answered the last one. An event of another kind than the
action asked for counts as that action's failure (a file not read, a digest not made, the provider
not reached). While verify runs, its answer goes to `verifyStep`, the same function whose fold is
`verifyRun`. -/
def step (s : State) (ev : Event) : State × Action :=
  let i := s.inputs
  match s.phase with
  | .evidence a =>
    match ev with
    | .file (.bytes b) =>
      match scanJson .file b with
      | some j => afterEvidence i a j
      | none => finishWith i (.refused .evidenceFile)
    | _ => finishWith i (.refused .evidenceFile)
  | .pdf a j =>
    match ev with
    | .digest (.digest dg) => afterDocument i a j (some ⟨.pdf, dg⟩)
    | _ => finishWith i (.refused .pdfFile)
  | .signers a j doc =>
    match ev with
    | .file (.bytes b) =>
      match scanJson .file b with
      | some js => if js.isNull then finishWith i (.usage nullSigners) else validateThen i a j doc (some js)
      | none => finishWith i (.refused .signersFile)
    | _ => finishWith i (.refused .signersFile)
  | .verify rpc e v =>
    let ans : Answer := match ev with
      | .answer an => an
      | _ => .unreachable
    verifyMove i rpc e (verifyStep v ans)
  | .ended => (s, .finish (.refused .evidenceFile))  -- not reached: `runFrom` stops at the ending

/-- The fold from a state and its pending action: the ending once an action is `finish`, or
`none` if the events run out before. Events after the ending are not read. -/
def runFrom : State → Action → List Event → Option Ending
  | _, .finish e, _ => some e
  | _, .readFile _, [] => none
  | _, .hashFile _, [] => none
  | _, .ask _ _, [] => none
  | s, .readFile _, ev :: evs => runFrom (step s ev).1 (step s ev).2 evs
  | s, .hashFile _, ev :: evs => runFrom (step s ev).1 (step s ev).2 evs
  | s, .ask _ _, ev :: evs => runFrom (step s ev).1 (step s ev).2 evs

/-- The run of the command on `i`, with the shell's events in order: the ending, or `none` if the
events run out first. -/
def run (i : Inputs) (evs : List Event) : Option Ending :=
  runFrom (start i).1 (start i).2 evs

/-- The actions and the events that answered them, from a state and its pending action, in
reverse order after `acc` (a loop: the C has no recursion). The final `finish` is not listed (no
event answers it). -/
def traceAcc : List (Action × Event) → State → Action → List Event → List (Action × Event)
  | acc, _, .finish _, _ => acc
  | acc, _, .readFile _, [] => acc
  | acc, _, .hashFile _, [] => acc
  | acc, _, .ask _ _, [] => acc
  | acc, s, .readFile p, ev :: evs => traceAcc ((.readFile p, ev) :: acc) (step s ev).1 (step s ev).2 evs
  | acc, s, .hashFile p, ev :: evs => traceAcc ((.hashFile p, ev) :: acc) (step s ev).1 (step s ev).2 evs
  | acc, s, .ask u q, ev :: evs => traceAcc ((.ask u q, ev) :: acc) (step s ev).1 (step s ev).2 evs

/-- The actions and the events that answered them, in order, from a state and its pending
action. -/
def traceFrom (s : State) (a : Action) (evs : List Event) : List (Action × Event) :=
  (traceAcc [] s a evs).reverse

/-- The actions of the run of `i` and the events that answered them. -/
def trace (i : Inputs) (evs : List Event) : List (Action × Event) :=
  traceFrom (start i).1 (start i).2 evs

end Checker
