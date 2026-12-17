/-
The one Ethereum transaction shape that the service accepts: decoding a signed type-2 (EIP-1559)
transaction, recovering its sender, checking it against the expected chain, sender and payload,
and the gas its input data costs.

Reference: `decode`, `check` and `calldata_gas` in ethereum.py
(lines 23-32 and 96-161), with what the libraries it calls refuse: eth-account 0.14.0's typed
transactions, rlp 5.0.0's strict decoder and integer sedes, and eth-keys 0.8.0's recovery, as
installed with the service. `decodeTx` and `check` make the Python's tests in the Python's order,
and each refusal carries the reason that the Python's `InvalidTransaction` carries:

  ethereum.py   test                                                      reason
  99-100        fewer than 2 or more than 512 bytes                       encoding
  101-102       the first byte is not 2                                   type
  103-107       the rest is not one canonical RLP item of the 12 fields   encoding
                of the shape below, or `r` or `s` is 0
  108-109       (an empty list in an integer slot: Lean refuses it at     encoding
                103-107 already; both give the same reason)
  110-111       `v` not 0 or 1, `s` not in 1 .. n / 2, `r` not in 1 .. n-1 signature
  112-115       no public key can be recovered                            signature
  134-135       the chain id is not the expected one                      chain
  136-137       `to` is empty                                             recipient
  138-140       the recovered address is not the expected sender          sender
  141-142       `to` is not the recovered address                         recipient
  143-144       the value is not 0                                        value
  145-146       the access list is not empty                              access_list
  147-151       the data is not a protocol payload                        payload
  152-153       an expected payload was given and the data differ         commitment
  154-155       the gas is below `calldataGas` of the data                gas
  156-157       the priority fee is above the maximum fee                 fees
  158-160       the chain id is 0: `TxIntent` raises a plain `ValueError` (no reason)

The 12 fields, in this order, as eth-account reads them
(eth_account/typed_transactions/dynamic_fee_transaction.py, lines 61-77, and
`access_list_sede_type`, access_list_transaction.py, lines 55-62): chainId, nonce,
maxPriorityFeePerGas, maxFeePerGas, gas (integers), to (a string of 0 or 20 bytes), value (an
integer), data (any string), accessList (a list of entries, each a list of exactly two items: a
string of exactly 20 bytes and a list of strings of exactly 32 bytes), v, r, s (integers). An
integer is a string with no leading zero byte, with no upper bound (`Rlp.natOf`). `r = 0` or
`s = 0` is refused by eth-account's `assert_valid_fields` (lines 108-133 of the same file) with
the other shape errors, so it gives `encoding`, not `signature`.

The sender is recovered with `Secp256k1.recover` on the signing hash: the Keccak-256 of the byte 2
and the RLP of the first nine fields (`Keccak.keccak256`, which is Keccak-256 by test). Only nesting
depth recurses in the compiled code: `Rlp.encode`, which `signingHash` calls on the first nine
fields, whose lists are nested 4 deep (the fields, the access list, an entry, its keys). Every
loop over bytes or over the items of a list is a tail call, which the compiled code makes a jump.

An executable file: the rules are at the top of `Checker/Protocol.lean`.
-/
module

prelude
public import Init.Data.List.Basic
public import Init.Data.UInt.Basic
public import CODE.Checker.Types
public import CODE.Checker.Arith
public import CODE.Checker.Protocol
public import CODE.Checker.Keccak
public import CODE.Checker.Secp256k1
public import CODE.Checker.Rlp

@[expose] public section

namespace Checker.Transaction

/-! ## The fields -/

/-- An entry of the access list: an address of 20 bytes and storage keys of 32 bytes each
(`access_list_sede_type`, eth_account/typed_transactions/access_list_transaction.py:55-62; the
Python reads a key as a number, `BigEndianInt(32)`, and here it stays its 32 bytes). -/
structure AccessEntry where
  address : List UInt8
  storageKeys : List (List UInt8)

/-- The 12 fields of a signed type-2 transaction, in the order of its RLP list. Numbers are
unbounded, as Python's integers are. -/
structure TxFields where
  chainId : Nat
  nonce : Nat
  maxPriorityFeePerGas : Nat
  maxFeePerGas : Nat
  gas : Nat
  to : List UInt8
  value : Nat
  data : List UInt8
  accessList : List AccessEntry
  v : Nat
  r : Nat
  s : Nat

/-! ## From the fields to RLP items -/

/-- The storage keys `ks` as string items, in order, after the items in `acc` (held the last
first). A loop. -/
def keysToItems : List (List UInt8) → List Rlp.Item → List Rlp.Item
  | [], acc => acc.reverse
  | k :: ks, acc => keysToItems ks (.bytes k :: acc)

/-- The entries `es` as items `[address, [keys]]`, in order, after the items in `acc` (held the
last first). A loop. -/
def entriesToItems : List AccessEntry → List Rlp.Item → List Rlp.Item
  | [], acc => acc.reverse
  | e :: es, acc =>
    entriesToItems es (.list [.bytes e.address, .list (keysToItems e.storageKeys [])] :: acc)

/-- The access list as an RLP item. -/
def accessListItem (al : List AccessEntry) : Rlp.Item :=
  .list (entriesToItems al [])

/-- The first nine fields as an RLP list: what is signed (the signature's three fields left out). -/
def unsignedItem (f : TxFields) : Rlp.Item :=
  .list [.bytes (Rlp.natBytes f.chainId), .bytes (Rlp.natBytes f.nonce),
    .bytes (Rlp.natBytes f.maxPriorityFeePerGas), .bytes (Rlp.natBytes f.maxFeePerGas),
    .bytes (Rlp.natBytes f.gas), .bytes f.to, .bytes (Rlp.natBytes f.value), .bytes f.data,
    accessListItem f.accessList]

/-- The 12 fields as an RLP list: a signed transaction is the byte 2 and the encoding of this. -/
def itemOfTx (f : TxFields) : Rlp.Item :=
  .list [.bytes (Rlp.natBytes f.chainId), .bytes (Rlp.natBytes f.nonce),
    .bytes (Rlp.natBytes f.maxPriorityFeePerGas), .bytes (Rlp.natBytes f.maxFeePerGas),
    .bytes (Rlp.natBytes f.gas), .bytes f.to, .bytes (Rlp.natBytes f.value), .bytes f.data,
    accessListItem f.accessList, .bytes (Rlp.natBytes f.v), .bytes (Rlp.natBytes f.r),
    .bytes (Rlp.natBytes f.s)]

/-- The hash that the signature signs, as a number: the Keccak-256 (`Keccak.keccak256`, which is
Keccak-256 by test) of the byte 2 and the encoding of the first nine fields, read big-endian. This
is the hash of the unsigned transaction that eth-account recovers the sender with
(`Account.recover_transaction`, ethereum.py:113). -/
def signingHash (f : TxFields) : Nat :=
  natOfBytes (Keccak.keccak256 (2 :: Rlp.encode (unsignedItem f)))

/-! ## From an RLP item to the fields -/

/-- An integer field: a string with no leading zero byte (`big_endian_int`). A list is refused:
the Python reads an empty list in an integer slot as 0 and then refuses the transaction because
its re-encoding differs (ethereum.py:108-109), with the same reason. -/
def natField : Rlp.Item → Option Nat
  | .bytes b => Rlp.natOf b
  | .list _ => none

/-- The field `to`: a string of 0 or 20 bytes (`Binary.fixed_length(20, allow_empty=True)`). -/
def toField : Rlp.Item → Option (List UInt8)
  | .bytes b => if b.length = 0 ∨ b.length = 20 then some b else none
  | .list _ => none

/-- The field `data`: any string. -/
def dataField : Rlp.Item → Option (List UInt8)
  | .bytes b => some b
  | .list _ => none

/-- Storage keys: strings of exactly 32 bytes, in order, after the keys in `acc` (held the last
first). A loop. -/
def keysOfItems : List Rlp.Item → List (List UInt8) → Option (List (List UInt8))
  | [], acc => some acc.reverse
  | .bytes k :: rest, acc => if k.length = 32 then keysOfItems rest (k :: acc) else none
  | .list _ :: _, _ => none

/-- Entries of the access list: each a list of exactly two items, a string of exactly 20 bytes
and a list of storage keys; in order, after the entries in `acc` (held the last first). A loop. -/
def entriesOfItems : List Rlp.Item → List AccessEntry → Option (List AccessEntry)
  | [], acc => some acc.reverse
  | .list [.bytes a, .list ks] :: rest, acc =>
    if a.length = 20 then
      match keysOfItems ks [] with
      | some keys => entriesOfItems rest ({ address := a, storageKeys := keys } :: acc)
      | none => none
    else none
  | _ :: _, _ => none

/-- The field `accessList`: a list of entries. -/
def accessListField : Rlp.Item → Option (List AccessEntry)
  | .list es => entriesOfItems es []
  | .bytes _ => none

/-- The 12 fields that an item stands for, if it is a list of exactly 12 items of the shape that
eth-account reads (`TypedTransaction.from_bytes` and `as_dict`, ethereum.py:104-105). -/
def txOfItem : Rlp.Item → Option TxFields
  | .list [i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11] =>
    match natField i0, natField i1, natField i2, natField i3, natField i4, toField i5,
        natField i6, dataField i7, accessListField i8, natField i9, natField i10,
        natField i11 with
    | some chainId, some nonce, some tip, some fee, some gas, some to, some value, some data,
        some al, some v, some r, some s =>
      some { chainId := chainId, nonce := nonce, maxPriorityFeePerGas := tip,
             maxFeePerGas := fee, gas := gas, to := to, value := value, data := data,
             accessList := al, v := v, r := r, s := s }
    | _, _, _, _, _, _, _, _, _, _, _, _ => none
  | _ => none

/-! ## decode -/

/-- `decode` (ethereum.py:96-116): the fields of a signed transaction of the allowed shape and
its sender's address (20 bytes), or the reason it is refused. The tests and their order are the
Python's (the table at the top of this file). The address is that of the public key that
`Secp256k1.recover` gives for `r`, `s`, `v` and the signing hash. -/
def decodeTx (raw : List UInt8) : Except TxReason (TxFields × List UInt8) :=
  if raw.length < 2 ∨ 512 < raw.length then .error .encoding
  else
    match raw with
    | [] => .error .encoding  -- not reached: `raw` has at least 2 bytes here
    | b0 :: rest =>
      if b0 ≠ 2 then .error .type
      else
        match Rlp.decode rest with
        | none => .error .encoding
        | some item =>
          match txOfItem item with
          | none => .error .encoding
          | some f =>
            if f.r = 0 ∨ f.s = 0 then .error .encoding
            else if ¬ f.v < 2 ∨ ¬ (0 < f.s ∧ f.s ≤ Secp256k1.n / 2) ∨
                ¬ (0 < f.r ∧ f.r < Secp256k1.n) then .error .signature
            else
              match Secp256k1.recover f.r f.s f.v (signingHash f) with
              | none => .error .signature
              | some (qx, qy) => .ok (f, Secp256k1.address qx qy)

/-! ## calldata_gas -/

/-- The zero bytes and the other bytes of `d`, counted onto `zeros` and `others`. A loop. -/
def countBytes : (d : List UInt8) → (zeros others : Nat) → Nat × Nat
  | [], zeros, others => (zeros, others)
  | x :: xs, zeros, others =>
    if x = 0 then countBytes xs (zeros + 1) others else countBytes xs zeros (others + 1)

/-- `calldata_gas` (ethereum.py:23-32): the larger of the standard intrinsic cost,
21,000 + 4 per zero byte + 16 per other byte, and the EIP-7623 floor,
21,000 + 10 * (zero bytes + 4 * other bytes). -/
def calldataGas (data : List UInt8) : Nat :=
  match countBytes data 0 0 with
  | (zeros, others) => max (21000 + 4 * zeros + 16 * others) (21000 + 10 * (zeros + 4 * others))

/-! ## check -/

/-- Whether two byte strings are equal. A loop. -/
def bytesEq : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | x :: xs, y :: ys => if x = y then bytesEq xs ys else false
  | _, _ => false

/-- Whether an expected payload was given and `data` differs from it
(`expected_payload is not None and data != expected_payload`, ethereum.py:152). -/
def differsFromExpected (data : List UInt8) : Option (List UInt8) → Bool
  | some e => !bytesEq data e
  | none => false

/-- What a signature authorizes (`TxIntent`, ethereum.py:44-54): the chain id, the sender's
address (20 bytes), the nonce, the gas limit, the two fees and the data. -/
structure TxIntent where
  chainId : Nat
  sender : List UInt8
  nonce : Nat
  gasLimit : Nat
  maxFeePerGas : Nat
  maxPriorityFeePerGas : Nat
  data : List UInt8

/-- A checked transaction (`Transaction`, ethereum.py:75-80): its bytes, its hash (the
Keccak-256 of the bytes, by `Keccak.keccak256`, which is Keccak-256 by test) and its intent. -/
structure Checked where
  raw : List UInt8
  hash : List UInt8
  intent : TxIntent

/-- `check` (ethereum.py:129-161): the transaction in `raw` if it is exactly the allowed shape,
on chain `chainId`, from `sender` (20 bytes) to itself, with zero value, an empty access list, a
protocol payload (equal to `expected` when that is given), enough gas for it, and a priority fee
of at most the maximum fee. Otherwise the reason, in the Python's order (the table at the top of
this file); `noReason` where the Python raises a plain `ValueError`: a chain id of 0, which
`TxIntent` refuses (ethereum.py:61, through line 158) after every other test passed.

`sender` is compared as 20 bytes. The Python takes an address in any form that eth-utils'
`to_checksum_address` accepts and raises a `ValueError` at line 139 for anything else, after the
tests of lines 134-137; here a `sender` that is not the recovered address's 20 bytes gives
`sender` at that point. -/
def check (raw : List UInt8) (chainId : Nat) (sender : List UInt8)
    (expected : Option (List UInt8)) : Except TxRefusal Checked :=
  match decodeTx raw with
  | .error r => .error (.reason r)
  | .ok (f, recovered) =>
    if f.chainId ≠ chainId then .error (.reason .chain)
    else if f.to.length = 0 ∨ f.to.length ≠ 20 then .error (.reason .recipient)
    else if !bytesEq recovered sender then .error (.reason .sender)
    else if !bytesEq f.to recovered then .error (.reason .recipient)
    else if f.value ≠ 0 then .error (.reason .value)
    else if f.accessList.length ≠ 0 then .error (.reason .accessList)
    else
      match parsePayload f.data with
      | .error _ => .error (.reason .payload)
      | .ok _ =>
        if differsFromExpected f.data expected then .error (.reason .commitment)
        else if f.gas < calldataGas f.data then .error (.reason .gas)
        else if f.maxFeePerGas < f.maxPriorityFeePerGas then .error (.reason .fees)
        else if f.chainId = 0 then .error .noReason
        else
          .ok { raw := raw, hash := Keccak.keccak256 raw,
                intent := { chainId := f.chainId, sender := recovered, nonce := f.nonce,
                            gasLimit := f.gas, maxFeePerGas := f.maxFeePerGas,
                            maxPriorityFeePerGas := f.maxPriorityFeePerGas, data := f.data } }

end Checker.Transaction
