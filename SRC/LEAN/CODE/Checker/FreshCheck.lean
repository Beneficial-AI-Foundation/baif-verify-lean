module

prelude
public import Init.Data.List.Basic
public import Init.Data.UInt.Basic
public import CODE.Checker.Types
public import CODE.Checker.Api
public import CODE.Checker.ChainTypes
public import CODE.Checker.ChainView

@[expose] public section

namespace Checker.Chain

/-- How `check_identity` ended: the provider is the network (`pass`); its chain id differs, or the
pinned genesis block has another hash (`mismatch`: `ChainUnavailable
("provider_identity")`); or a question failed. -/
inductive IdentityEnd where
  | pass
  | mismatch
  | failed (f : ProviderFail)

/-- Where `check_identity` stands: waiting for the chain id, or for block 0. -/
inductive IdentityStage where
  | chainId
  | genesis

/-- `check_identity`'s state between two answers: the chain id and genesis it holds the provider
to, and the question it waits on. `work` stays 0: identity makes no signature recovery. -/
structure IdentityState where
  work : Nat
  stage : IdentityStage
  chainId : Nat
  genesis : Option (List UInt8)

/-- `check_identity(chain_id, genesis)`'s first move (chain.py:223): ask `eth_chainId`. -/
def identityStart (chainId : Nat) (genesis : Option (List UInt8)) : Move IdentityState IdentityEnd :=
  .ask .chainId ⟨0, .chainId, chainId, genesis⟩

/-- `check_identity`'s next move on an answer (chain.py:221-228, with `chain_id` and `block` at
chain.py:174-179): a provider failure ends it (`failed`); the chain id goes through `quantity` (a
malformed answer is `failed .malformed`, `null` included), another chain id is `mismatch`; only
when the chain id is equal and the genesis is given and not empty (`if genesis_hash`, chain.py:225:
`bytes.fromhex("")` is empty) block 0 is asked, not full; then a malformed answer is `failed
.malformed`, `null` is a provider gap, another hash is `mismatch`, else `pass`. -/
def identityStep (s : IdentityState) (a : Answer) : Move IdentityState IdentityEnd :=
  match a with
  | .unreachable => .done (.failed .unreachable) s
  | .rpcError => .done (.failed .rpcError) s
  | .result d =>
    match s.stage with
    | .chainId =>
      match quantity d with
      | none => .done (.failed .malformed) s
      | some c =>
        if c ≠ s.chainId then .done .mismatch s
        else if s.genesis.getD [] = [] then .done .pass s
        else .ask (.block (.num 0) false) { s with stage := .genesis }
    | .genesis =>
      match readBlock d with
      | .malformed => .done (.failed .malformed) s
      | .absent => .done (.failed .unreachable) s
      | .ok b => if some b.hash = s.genesis then .done .pass s else .done .mismatch s

/-- `check_identity(chain_id, genesis)` (chain.py:221-228) over a list of answers: the fold of
`identityStep`. Complete. -/
def identityRun (chainId : Nat) (genesis : Option (List UInt8)) (as : List Answer) :
    SubRun IdentityEnd :=
  drive identityStep IdentityState.work (identityStart chainId genesis) as []

/-- What fresh_check is given (checks.py:26): the chain id and genesis, the signed bytes `raw`,
the hash `txHash` (32 bytes), the sender's 20 bytes for `Transaction.check`, the expected payload
(81 bytes), and the block `number`, `blockHash` (32 bytes) and `index` to hold the transaction
to. -/
structure FreshEnv where
  chainId : Nat
  genesis : Option (List UInt8)
  raw : List UInt8
  txHash : List UInt8
  sender : List UInt8
  expected : List UInt8
  number : Nat
  blockHash : List UInt8
  index : Nat

/-- How fresh_check ended: valid, with the block it checked (whose timestamp is the recorded date),
or a `Verdict`. -/
inductive FreshEnd where
  | valid (blk : Block)
  | verdict (v : Verdict)

/-- The number and hash of a finalized head as fresh_check compares them (checks.py:44-48), or
`none` for `null`. Only these two facts of a head are kept: the state keeps no answer it has
consumed. -/
abbrev Head := Option (Nat × List UInt8)

/-- The head facts of a block read that is not malformed. -/
def headFacts : Read Block → Head
  | .ok b => some (b.number, b.hash)
  | _ => none

/-- The block of a read that is not malformed, or `none` for `null`. -/
def optBlock : Read Block → Option Block
  | .ok b => some b
  | _ => none

/-- The receipt of a read that is not malformed, or `none` for `null`. -/
def optReceipt : Read Receipt → Option Receipt
  | .ok r => some r
  | _ => none

/-- Where fresh_check stands after its local check: running `check_identity` (with the work done
before it, `w`), or waiting for one of its four answers (checks.py:38-41), with what the earlier
ones said: the head before, the receipt, the block. The block of height `number` is kept from
its answer to the next one, because fresh_check ends with it (`valid`): the only answer a state
holds after it is consumed, for one step (its list of slices points into that answer). -/
inductive FreshStage where
  | identity (w : Nat) (s : IdentityState)
  | before
  | receipt (before : Head)
  | block (before : Head) (rc : Option Receipt)
  | after (before : Head) (rc : Option Receipt) (blk : Option Block)

/-- fresh_check's state between two answers: its environment, the stage, and the work (one
signature recovery, the local check). -/
structure FreshState where
  work : Nat
  env : FreshEnv
  stage : FreshStage

/-- A missing block or head is a provider gap. A missing receipt means
the history may be pruned. Neither permits a decision about finality.
With all four answers, both heads must cover the transaction. Equal
heights require equal hashes. Pending requires a matching position too.
An orphan receipt and a gap at the claimed position cannot refute a file. -/
def freshVerdict (env : FreshEnv) (before : Head) (rc : Option Receipt) (blk : Option Block)
    (after : Head) : FreshEnd :=
  match before, after, blk with
  | some (bn, bh), some (an, ah), some k =>
    match rc with
    | none => .verdict ⟨.unavailable, .pruned⟩
    | some r =>
      if r.blockHash = k.hash ∧ k.txAt r.transactionIndex = none then .verdict ⟨.unavailable, .providerUnreachable⟩
      else if an + 1 < bn ∨ (an = bn ∧ ah ≠ bh) then .verdict ⟨.unavailable, .inconsistentView⟩
      else if bn < env.number then
        if k.number = env.number ∧ r.txHash = env.txHash ∧ r.blockNumber = env.number ∧
            r.blockHash = env.blockHash ∧ r.transactionIndex = env.index ∧ k.hash = env.blockHash ∧
            k.txAt env.index = some env.txHash then .verdict ⟨.unavailable, .notFinal⟩
        else .verdict ⟨.unavailable, .inconsistentView⟩
      else if an < env.number then .verdict ⟨.unavailable, .inconsistentView⟩
      else if k.number ≠ env.number ∨ r.txHash ≠ env.txHash then .verdict ⟨.unavailable, .providerUnreachable⟩
      else if r.blockHash ≠ k.hash ∧ (r.blockNumber = k.number ∨
          (k.hash = env.blockHash ∧ k.txAt env.index = none)) then .verdict ⟨.unavailable, .inconsistentView⟩
      else if r.status = 1 ∧ r.blockNumber = env.number ∧ r.blockHash = env.blockHash ∧
          r.transactionIndex = env.index ∧ k.hash = env.blockHash ∧ k.txAt env.index = some env.txHash
      then .valid k
      else .verdict ⟨.inconsistent, .contradictsFinalizedHistory⟩
  | _, _, _ => .verdict ⟨.unavailable, .providerUnreachable⟩

/-- What fresh_check does once `check_identity` ended, after the work `w`: on `pass`, ask the
finalized head; on any other end, `unavailable`, `provider_unreachable` (checks.py:42-43 catches
every `ChainUnavailable`, `provider_identity` included). -/
def freshAfterIdentity (env : FreshEnv) (x : IdentityEnd) (w : Nat) : Move FreshState FreshEnd :=
  match x with
  | .pass => .ask (.block .finalized false) ⟨w, env, .before⟩
  | _ => .done (.verdict ⟨.unavailable, .providerUnreachable⟩) ⟨w, env, .before⟩

/-- fresh_check's first move (checks.py:30-37): the local check of `raw` (the one counted
recovery; a refusal with a reason is `invalid` with its `LOCAL` code; a chain id of 0, where
`TxIntent` raises a plain `ValueError` that nothing catches, is refused), then the stated hash
(`invalid`, `signature`), then identity's first question. -/
def freshStart (env : FreshEnv) : Move FreshState FreshEnd :=
  match recover 0 (.check env.raw env.chainId env.sender env.expected) with
  | (w, .checked (.error .noReason)) => .refused .chainIdZero ⟨w, env, .before⟩
  | (w, .checked (.error (.reason r))) => .done (.verdict ⟨.invalid, localReason r⟩) ⟨w, env, .before⟩
  | (w, .checked (.ok t)) =>
    if t.hash ≠ env.txHash then .done (.verdict ⟨.invalid, .signature⟩) ⟨w, env, .before⟩
    else
      (identityStart env.chainId env.genesis).within IdentityState.work
        (fun s => ⟨w + s.work, env, .identity w s⟩) (fun x iw => freshAfterIdentity env x (w + iw))
  | (w, .decoded _) => .refused .chainIdZero ⟨w, env, .before⟩  -- not reached: `recover` of a check

/-- The verdict when one of the four questions failed: any `ChainUnavailable` (a malformed answer
included) or `RpcError` is `unavailable`, `provider_unreachable` (checks.py:42-43). -/
def freshFailed (s : FreshState) : Move FreshState FreshEnd :=
  .done (.verdict ⟨.unavailable, .providerUnreachable⟩) s

/-- fresh_check's next move on an answer: `identityStep` while identity runs (through
`Move.within`), then the finalized head, the receipt, the block `number`, the finalized head
again, each answer read when it comes (a failure or a malformed answer ends it), all four asked
before anything is compared; then `freshVerdict`. -/
def freshStep (s : FreshState) (a : Answer) : Move FreshState FreshEnd :=
  match s.stage with
  | .identity w is =>
    (identityStep is a).within IdentityState.work
      (fun is' => ⟨w + is'.work, s.env, .identity w is'⟩) (fun x iw => freshAfterIdentity s.env x (w + iw))
  | .before =>
    match a with
    | .result d =>
      match readBlock d with
      | .malformed => freshFailed s
      | r => .ask (.receipt s.env.txHash) { s with stage := .receipt (headFacts r) }
    | _ => freshFailed s
  | .receipt b =>
    match a with
    | .result d =>
      match readReceipt d with
      | .malformed => freshFailed s
      | r => .ask (.block (.num s.env.number) false) { s with stage := .block b (optReceipt r) }
    | _ => freshFailed s
  | .block b rc =>
    match a with
    | .result d =>
      match readBlock d with
      | .malformed => freshFailed s
      | r => .ask (.block .finalized false) { s with stage := .after b rc (optBlock r) }
    | _ => freshFailed s
  | .after b rc blk =>
    match a with
    | .result d =>
      match readBlock d with
      | .malformed => freshFailed s
      | r => .done (freshVerdict s.env b rc blk (headFacts r)) { s with stage := .before }
    | _ => freshFailed s

/-- `fresh_check` with `fallback = None` (checks.py:26-54, 66) over a list of answers: the fold of
`freshStep`. Complete. -/
def freshCheckRun (env : FreshEnv) (as : List Answer) : SubRun FreshEnd :=
  drive freshStep FreshState.work (freshStart env) as []

end Checker.Chain
