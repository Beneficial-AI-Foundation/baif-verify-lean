module

prelude
public import Init.Data.List.Basic
public import Init.Data.List.Impl
public import Init.Data.UInt.Basic
public import CODE.Checker.Types
public import CODE.Checker.Api
public import CODE.Checker.ChainTypes
public import CODE.Checker.ChainView

@[expose] public section

namespace Checker.Chain

/-- What locate is given (checks.py:89):
  - `chainId`, and `sender` as the file wrote it (sent unchanged in the nonce question, compared
    lower-cased with a listed `from`), and `sender20`, its 20 bytes for `Transaction.check`;
  - `expected`, the payload of the commitment (81 bytes);
  - `raw`, the file's signed bytes, and `others`, the bytes of every other attempt in file order
    (locate reads at most the first `2 * siblings` of them);
  - `statedNumber`, the number of the block the file names (its hash, which the Python passes
    as `stated[1]`, is read only to fill `Located.how`, which the command never reads: it is
    not given);
  - `back` and `ahead`, the search window. -/
structure LocateEnv where
  chainId : Nat
  sender : List UInt8
  sender20 : List UInt8
  expected : List UInt8
  raw : List UInt8
  others : List (List UInt8)
  statedNumber : Nat
  back : Nat
  ahead : Nat

/-- How locate ended: where the transaction is (`found`), or a `Verdict`. -/
inductive LocateEnd where
  | found (l : Located)
  | verdict (v : Verdict)

/-- A candidate transaction of step 1 (checks.py:104-113): its checked bytes and their hash. -/
structure Cand where
  raw : List UInt8
  hash : List UInt8

/-- Where locate stands, each waiting for one answer:
  - `byReceipt c rest`: step 1, the receipt of the candidate `c` (`rest` the candidates after it);
  - `byBlock c rest r`: step 1, the block that `c`'s receipt `r` names;
  - `nonce`: step 2, the sender's nonce at `finalized`;
  - `head`: step 3, the finalized head;
  - `search n hi`: step 3, the full block `n` (the last height to search is `hi`);
  - `found c n bh i t`: step 3, the receipt of the listed transaction `c` found at height `n`, in
    the block of hash `bh` and timestamp `t`, at index `i`. -/
inductive LocateStage where
  | byReceipt (c : Cand) (rest : List Cand)
  | byBlock (c : Cand) (rest : List Cand) (r : Receipt)
  | nonce
  | head
  | search (n hi : Nat)
  | found (c : Cand) (n : Nat) (bh : List UInt8) (i : Nat) (t : Nat)

/-- locate's state between two answers: its environment, the sender in lower case (as a listed
`from` is compared, checks.py:139), the nonce of the file's transaction as the first check read it
(checks.py:104), the stage, and the work (each call of `Transaction.check` and `decodeTx`). No
answer and no block is kept: only these facts and at most 17 candidates of at most 512 bytes. -/
structure LocateState where
  work : Nat
  env : LocateEnv
  senderLower : List UInt8
  nonce : Nat
  stage : LocateStage

/-- ASCII lower case of a byte (`str.lower()` on the sender, which is ASCII: protocol.py:81). -/
def lowerAscii (b : UInt8) : UInt8 := if 0x41 ≤ b ∧ b ≤ 0x5A then b + 32 else b

/-- The candidates of step 1 (checks.py:104-113): for each of `others` (the first `2 * siblings`
other attempts), stop once more than `siblings` candidates are held; else check it (one counted
recovery): a refusal with a reason skips it (`continue`), a chain id of 0 is refused (a plain
`ValueError`, which the `except` of checks.py:110 does not catch; `.error w`); a transaction with
the first check's nonce and a hash not yet held is added at the end. -/
def candidates (env : LocateEnv) (nonce : Nat) :
    List (List UInt8) → Nat → List Cand → Except Nat (Nat × List Cand)
  | [], w, acc => .ok (w, acc)
  | o :: os, w, acc =>
    if siblings < acc.length then .ok (w, acc)
    else
      match recover w (.check o env.chainId env.sender20 env.expected) with
      | (w', .checked (.ok t)) =>
        if t.intent.nonce = nonce ∧ (acc.any (fun c => decide (c.hash = t.hash))) = false then
          candidates env nonce os w' (acc ++ [⟨t.raw, t.hash⟩])
        else candidates env nonce os w' acc
      | (w', .checked (.error (.reason _))) => candidates env nonce os w' acc
      | (w', .checked (.error .noReason)) => .error w'
      | (w', .decoded _) => .error w'  -- not reached: `recover` of a check

/-- A verdict `unavailable` with the reason `why`. -/
def unavailableBy (s : LocateState) (why : ChainReason) : Move LocateState LocateEnd :=
  .done (.verdict ⟨.unavailable, why⟩) s

/-- Step 1 goes on with the next candidate, or, when none is left, step 2 asks the sender's nonce
at `finalized` with the sender's text as the file wrote it (checks.py:129). -/
def nextCandidate (s : LocateState) : List Cand → Move LocateState LocateEnd
  | c :: rest => .ask (.receipt c.hash) { s with stage := .byReceipt c rest }
  | [] => .ask (.nonce s.env.sender) { s with stage := .nonce }

/-- How the search of one full block ended (checks.py:138-158): no transaction of the sender at
the nonce (`next`), a verdict, a refusal (a chain id of 0 at the check of checks.py:150, which no
`except` catches), or the listed transaction `c` at index `i` passed every test and its receipt is
to be asked. Each carries the work after it. -/
inductive ScanEnd where
  | next
  | verdict (v : Verdict) (w : Nat)
  | refused (w : Nat)
  | ask (c : Cand) (i : Nat) (w : Nat)

def scanListed (s : LocateState) : List JsonDoc → Nat → Nat → ScanEnd
  | [], _, _ => .next
  | ld :: rest, i, w =>
    match readListed ld with
    | none => .verdict ⟨.unavailable, .malformedAnswer⟩ w  -- not reached: `readFullBlock` read it
    | some ls =>
      if ls.sender ≠ s.senderLower ∨ ls.nonce < s.nonce then scanListed s rest (i + 1) w
      else if s.nonce < ls.nonce then .verdict ⟨.unavailable, .usedBeforeWindow⟩ w
      else if ls.type ≠ 2 then .verdict ⟨.unavailable, .nonceUsedByUnreadableTransaction⟩ w
      else
        match ls.signed with
        | .malformed => .verdict ⟨.unavailable, .malformedAnswer⟩ w
        | .tooLong _ => .verdict ⟨.unavailable, .inconsistentView⟩ w
        | .bytes raw =>
          match recover w (.decode raw) with
          | (w1, .decoded (.error _)) => .verdict ⟨.unavailable, .inconsistentView⟩ w1
          | (w1, .decoded (.ok (f, who))) =>
            if who ≠ s.env.sender20 ∨ f.nonce ≠ s.nonce then .verdict ⟨.unavailable, .inconsistentView⟩ w1
            else
              match recover w1 (.check raw s.env.chainId s.env.sender20 s.env.expected) with
              | (w2, .checked (.ok t)) => .ask ⟨t.raw, t.hash⟩ i w2
              | (w2, .checked (.error (.reason _))) => .verdict ⟨.invalid, .nonceUsedByOtherTransaction⟩ w2
              | (w2, .checked (.error .noReason)) => .refused w2
              | (w2, .decoded _) => .refused w2  -- not reached: `recover` of a check
          | (w1, .checked _) => .refused w1  -- not reached: `recover` of a decoding

/-- locate's first move (checks.py:99-121): the local check of the file's transaction (one counted
recovery; a refusal with a reason is `invalid` with its `LOCAL` code; a chain id of 0 is refused),
the candidates among the first `2 * siblings` other attempts (no question), then the first
candidate's receipt. -/
def locateStart (env : LocateEnv) : Move LocateState LocateEnd :=
  let st (w : Nat) (n : Nat) : LocateState := ⟨w, env, env.sender.map lowerAscii, n, .nonce⟩
  match recover 0 (.check env.raw env.chainId env.sender20 env.expected) with
  | (w, .checked (.error .noReason)) => .refused .chainIdZero (st w 0)
  | (w, .checked (.error (.reason r))) => .done (.verdict ⟨.invalid, localReason r⟩) (st w 0)
  | (w, .checked (.ok first)) =>
    match candidates env first.intent.nonce (env.others.take (2 * siblings)) w [⟨first.raw, first.hash⟩] with
    | .error w' => .refused .chainIdZero (st w' first.intent.nonce)
    | .ok (w', cs) => nextCandidate (st w' first.intent.nonce) cs
  | (w, .decoded _) => .refused .chainIdZero (st w 0)  -- not reached: `recover` of a check

/-- locate's next move on an answer. Every provider failure ends it (checks.py:162-163): an
`unreachable` answer or an RPC error is `provider_unreachable`; a result that fails its shape
check is `malformed_answer`.
  - Step 1 (checks.py:120-128): a `null` receipt goes on to the next candidate; else the block the
    receipt names (not full); a `null` block stops the check. Another hash or a hash missing at the
    receipt's index goes on to the next candidate; else found, with the receipt's block, index and
    status and the block's timestamp.
  - Step 2 (checks.py:129-130): the nonce at `finalized` at most the file's nonce is
    `not_in_final_history`; else the finalized head (`null`: `provider_unreachable`).
  - Step 3 (checks.py:134-159): the full blocks `max 1 (stated - back)` to
    `min head (stated + ahead)` in order (`null`: `provider_unreachable`), each searched by
    `scanListed`; the receipt of what it found (`null`: `pruned`; another block, hash or index:
    `inconsistent_view`); past the last block, `not_located`. -/
def locateStep (s : LocateState) (a : Answer) : Move LocateState LocateEnd :=
  match a with
  | .unreachable => unavailableBy s .providerUnreachable
  | .rpcError => unavailableBy s .providerUnreachable
  | .result d =>
    match s.stage with
    | .byReceipt c rest =>
      match readReceipt d with
      | .malformed => unavailableBy s .malformedAnswer
      | .absent => nextCandidate s rest
      | .ok r => .ask (.block (.num r.blockNumber) false) { s with stage := .byBlock c rest r }
    | .byBlock c rest r =>
      match readBlock d with
      | .malformed => unavailableBy s .malformedAnswer
      | .absent => unavailableBy s .providerUnreachable
      | .ok b =>
        if b.hash = r.blockHash ∧ b.txAt r.transactionIndex = some c.hash then
          .done (.found ⟨c.raw, c.hash, r.blockNumber, r.blockHash, r.transactionIndex, b.timestamp, r.status⟩) s
        else nextCandidate s rest
    | .nonce =>
      match quantity d with
      | none => unavailableBy s .malformedAnswer
      | some n =>
        if n ≤ s.nonce then unavailableBy s .notInFinalHistory
        else .ask (.block .finalized false) { s with stage := .head }
    | .head =>
      match readBlock d with
      | .malformed => unavailableBy s .malformedAnswer
      | .absent => unavailableBy s .providerUnreachable
      | .ok h =>
        let lo := max 1 (s.env.statedNumber - s.env.back)
        let hi := min h.number (s.env.statedNumber + s.env.ahead)
        if lo ≤ hi then .ask (.block (.num lo) true) { s with stage := .search lo hi }
        else unavailableBy s .notLocated
    | .search n hi =>
      match readFullBlock d with
      | .malformed => unavailableBy s .malformedAnswer
      | .absent => unavailableBy s .providerUnreachable
      | .ok fb =>
        match scanListed s fb.transactions 0 s.work with
        | .next =>
          if n < hi then .ask (.block (.num (n + 1)) true) { s with stage := .search (n + 1) hi }
          else unavailableBy s .notLocated
        | .verdict v w => .done (.verdict v) { s with work := w }
        | .refused w => .refused .chainIdZero { s with work := w }
        | .ask c i w => .ask (.receipt c.hash) { s with work := w, stage := .found c n fb.hash i fb.timestamp }
    | .found c n bh i t =>
      match readReceipt d with
      | .malformed => unavailableBy s .malformedAnswer
      | .absent => unavailableBy s .pruned
      | .ok r =>
        if r.blockNumber = n ∧ r.blockHash = bh ∧ r.transactionIndex = i then
          .done (.found ⟨c.raw, c.hash, n, bh, i, t, r.status⟩) s
        else unavailableBy s .inconsistentView

/-- `locate` (checks.py:89-163) over a list of answers: the fold of `locateStep`. Complete. -/
def locateRun (env : LocateEnv) (as : List Answer) : SubRun LocateEnd :=
  drive locateStep LocateState.work (locateStart env) as []

end Checker.Chain
