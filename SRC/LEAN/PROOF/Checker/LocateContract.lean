module

public import CODE.Checker.Locate

@[expose] public section

namespace Checker.LocateContract

open Checker.Chain

/-- End the search with a reason and a count of calls to check or decode. -/
def unavailable (why : ChainReason) (w : Nat) : SubRun LocateEnd :=
  .done (.verdict ⟨.unavailable, why⟩) [] w

/-- Consume one answer, preserving the question even when no answer remains.
An unreachable provider or RPC error stops the search (chain.py:166-172, checks.py:162-163). -/
def query (q : Question) (w : Nat) (answers : List Answer)
    (use : JsonDoc → List Answer → SubRun LocateEnd) : SubRun LocateEnd :=
  match answers with
  | [] => .starved [q] w
  | .result d :: rest =>
    match use d rest with
    | .starved qs k => .starved (q :: qs) k
    | .refused why qs k => .refused why (q :: qs) k
    | .done x qs k => .done x (q :: qs) k
  | _ :: _ => .done (.verdict ⟨.unavailable, .providerUnreachable⟩) [q] w

/-- The search found a matching replacement. Require its receipt to point back
to precisely this height, block hash and position (checks.py:153-158). -/
def confirm (tx : Transaction.Checked) (n idx : Nat) (b : FullBlock)
    (w : Nat) (answers : List Answer) : SubRun LocateEnd :=
  query (.receipt tx.hash) w answers fun d _ =>
    match readReceipt d with
    | .absent => unavailable .pruned w
    | .malformed => unavailable .malformedAnswer w
    | .ok r =>
      if (r.blockNumber, r.blockHash, r.transactionIndex) = (n, b.hash, idx) then
        .done (.found ⟨tx.raw, tx.hash, n, b.hash, idx, b.timestamp, r.status⟩) [] w
      else unavailable .inconsistentView w

def judge (env : LocateEnv) (nonce n idx : Nat) (b : FullBlock) (l : Listed)
    (w : Nat) (answers : List Answer) : SubRun LocateEnd :=
  if l.nonce > nonce then unavailable .usedBeforeWindow w
  else if l.type ≠ 2 then unavailable .nonceUsedByUnreadableTransaction w
  else
    match l.signed with
    | .malformed => unavailable .malformedAnswer w
    | .tooLong _ => unavailable .inconsistentView w
    | .bytes raw =>
      match Transaction.decodeTx raw with
      | .error _ => unavailable .inconsistentView (w + 1)
      | .ok (fields, sender) =>
        if sender = env.sender20 ∧ fields.nonce = nonce then
          match Transaction.check raw env.chainId env.sender20 (some env.expected) with
          | .ok tx => confirm tx n idx b (w + 2) answers
          | .error (.reason _) => .done (.verdict ⟨.invalid, .nonceUsedByOtherTransaction⟩) [] (w + 2)
          | .error .noReason => .refused .chainIdZero [] (w + 2)
        else unavailable .inconsistentView (w + 1)

/-- Ask for full blocks at exactly these heights until a failure or the first
relevant transaction. The selection function in locate_spec is Spec.firstRelevant,
a search by index through the parsed list (checks.py:134-141,159). -/
def blocks (env : LocateEnv) (nonce w : Nat) (select : FullBlock → Option (Nat × Listed)) :
    List Nat → List Answer → SubRun LocateEnd
  | [], _ => unavailable .notLocated w
  | n :: ns, answers =>
    query (.block (.num n) true) w answers fun d rest =>
      match readFullBlock d with
      | .absent => unavailable .providerUnreachable w
      | .malformed => unavailable .malformedAnswer w
      | .ok b =>
        match select b with
        | none => blocks env nonce w select ns rest
        | some (idx, l) => judge env nonce n idx b l w rest

/-- After exhausting the receipts, search only if the finalized nonce has
advanced. Cap the inclusive range at the returned head (checks.py:129-137). -/
def history (env : LocateEnv) (nonce w : Nat) (select : FullBlock → Option (Nat × Listed))
    (answers : List Answer) : SubRun LocateEnd :=
  query (.nonce env.sender) w answers fun d rest =>
    match quantity d with
    | none => unavailable .malformedAnswer w
    | some count =>
      if count ≤ nonce then unavailable .notInFinalHistory w
      else query (.block .finalized false) w rest fun head tail =>
        match readBlock head with
        | .absent => unavailable .providerUnreachable w
        | .malformed => unavailable .malformedAnswer w
        | .ok h =>
          let lo := max 1 (env.statedNumber - env.back)
          let hi := min h.number (env.statedNumber + env.ahead)
          blocks env nonce w select (List.range' lo (hi + 1 - lo)) tail

/-- Ask about every candidate in order until finding one at its receipt's
index in the block with that hash. Skip a missing receipt or a stale location.
Stop on a missing block.
Only after the last miss use the nonce and block search (checks.py:120-129). -/
def receipts (env : LocateEnv) (nonce w : Nat) (select : FullBlock → Option (Nat × Listed)) :
    List Transaction.Checked → List Answer → SubRun LocateEnd
  | [], answers => history env nonce w select answers
  | tx :: txs, answers =>
    query (.receipt tx.hash) w answers fun d rest =>
      match readReceipt d with
      | .malformed => unavailable .malformedAnswer w
      | .absent => receipts env nonce w select txs rest
      | .ok r =>
        query (.block (.num r.blockNumber) false) w rest fun block tail =>
          match readBlock block with
          | .malformed => unavailable .malformedAnswer w
          | .absent => unavailable .providerUnreachable w
          | .ok b =>
            if b.hash = r.blockHash ∧ (b.transactions[r.transactionIndex]?).bind hash32 = some tx.hash then
              .done (.found ⟨tx.raw, tx.hash, r.blockNumber, r.blockHash, r.transactionIndex,
                b.timestamp, r.status⟩) [] w
            else receipts env nonce w select txs tail

end Checker.LocateContract
