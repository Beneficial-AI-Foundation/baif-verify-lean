module

prelude
public import Init.Data.List.Basic
public import Init.Data.UInt.Basic
public import CODE.Checker.Types
public import CODE.Checker.Api
public import CODE.Checker.ChainTypes
public import CODE.Checker.Json
public import CODE.Checker.Rlp
public import CODE.Checker.Keccak
public import CODE.Checker.Transaction

@[expose] public section

namespace Checker.Chain

/-- 9999-12-31T23:59:59Z in seconds: the last block time that `datetime.fromtimestamp` accepts
(spec section 1.5). -/
def maxTimestamp : Nat := 253402300799

/-- What a reader made of one result: `null` where the Python gives `None` (`absent`), the typed
facts (`ok`), or a failed shape check (`malformed`). -/
inductive Read (α : Type) where
  | absent
  | ok (x : α)
  | malformed

/-- `Block` (chain.py:54-60), as far as the checker reads it. `timestamp` in seconds, at most
`maxTimestamp`. `transactions` holds one slice per entry of the answer's `transactions`, each a
string that `hash32` accepted when the list was read (checked in place, no decoded copy kept).
`baseFeePerGas` is checked when present. ProviderView reads it for comparisons. -/
structure Block where
  number : Nat
  hash : List UInt8
  timestamp : Nat
  transactions : List JsonDoc

/-- `FullBlock` (chain.py:96-101). `transactions` holds one slice per listed transaction, each an
object that `readListed` accepts (the Python checks every one, whoever sent it, chain.py:140). -/
structure FullBlock where
  number : Nat
  hash : List UInt8
  timestamp : Nat
  transactions : List JsonDoc

/-- `Listed` (chain.py:63-73): `sender` is the node's `from`, lower-cased (ASCII); `type` is 0
when the key is missing (chain.py:130); `doc` is the slice of the whole object, for `signed`. -/
structure Listed where
  hash : List UInt8
  sender : List UInt8
  nonce : Nat
  type : Nat
  doc : JsonDoc

/-- Retain the transaction hash so the finality test itself binds it to
the request. ProviderView also compares gas and price between reads. -/
structure Receipt where
  status : Nat
  blockNumber : Nat
  blockHash : List UInt8
  transactionIndex : Nat
  txHash : List UInt8

/-! ## Strings: `0x` and hexadecimal digits (chain.py:20-51)

A string is read one code point at a time, in place (`JsonDoc.foldStr`), so that a long one is
never copied: each pattern of chain.py is matched against `value.lower()`, and no code point
outside ASCII lowers to a text holding one of `0-9`, `a-f`, `x` (spec section 1.3), so the ASCII
lower case of each code point is enough (`Spec.lowerC`). -/

/-- ASCII lower case of a code point. -/
def lowerCode (c : Nat) : Nat := if 0x41 ≤ c ∧ c ≤ 0x5A then c + 32 else c

/-- A lower-case hexadecimal digit. -/
def isHexCode (c : Nat) : Bool := (0x30 ≤ c && c ≤ 0x39) || (0x61 ≤ c && c ≤ 0x66)

/-- The value of a lower-case hexadecimal digit. -/
def hexCodeVal (c : Nat) : Nat := if c ≤ 0x39 then c - 0x30 else c - 0x61 + 10

/-- The value of lower-case hexadecimal digits. -/
def hexCodesVal (cs : List Nat) : Nat := cs.foldl (fun n c => 16 * n + hexCodeVal c) 0

/-- The bytes of lower-case hexadecimal digits, two per byte, after `acc` (held the last first);
an odd last digit is dropped. A loop. -/
def hexCodesBytesLoop : List Nat → List UInt8 → List UInt8
  | a :: b :: rest, acc => hexCodesBytesLoop rest ((16 * hexCodeVal a + hexCodeVal b).toUInt8 :: acc)
  | _, acc => acc.reverse

/-- The bytes of lower-case hexadecimal digits, two per byte (`Spec.hexBytesOf`). -/
def hexCodesBytes (cs : List Nat) : List UInt8 := hexCodesBytesLoop cs []

/-- One code point of a string read as `0x` then hexadecimal digits: `(k, ds)` after `k` code
points, `ds` the lower-cased digits read so far (the last first; `k - 2` of them). The first two
must lower to `0` and `x`; the others must lower to hexadecimal digits, at most `most` of them
when `most` is given. -/
def prefixedHexStep (most : Option Nat) (st : Nat × List Nat) (c : Nat) : Option (Nat × List Nat) :=
  match st with
  | (k, ds) =>
    let l := lowerCode c
    if k = 0 then (if l = 0x30 then some (1, ds) else none)
    else if k = 1 then (if l = 0x78 then some (2, ds) else none)
    else if most.all (fun m => decide (k - 2 < m)) = true ∧ isHexCode l = true then some (k + 1, l :: ds)
    else none

/-- The lower-cased digits after `0x` of a string that lowers to `0x` and hexadecimal digits (at
most `most` of them when given), in order; `none` for any other value. The string is read in place
and the reading stops at the first code point that does not fit, so a long string given a bound
costs no memory. -/
def hexDigitsOf (most : Option Nat) (v : JsonDoc) : Option (List Nat) :=
  match v.foldStr (prefixedHexStep most) (0, []) with
  | some (k, ds) => if 2 ≤ k then some ds.reverse else none
  | none => none

/-- `quantity` (chain.py:30-33): a string whose lower-cased form matches
`0x(0|[1-9a-f][0-9a-f]{0,63})`, read as hexadecimal (`Spec.quantityOf`). -/
def quantity (v : JsonDoc) : Option Nat :=
  match hexDigitsOf (some 64) v with
  | some ds => if ds = [0x30] ∨ (ds ≠ [] ∧ ds.head? ≠ some 0x30) then some (hexCodesVal ds) else none
  | none => none

/-- `hash32` (chain.py:36-39): a string whose lower-cased form matches `0x[0-9a-f]{64}`, as 32
bytes (`Spec.hash32Of`). -/
def hash32 (v : JsonDoc) : Option (List UInt8) :=
  match hexDigitsOf (some 64) v with
  | some ds => if ds.length = 64 then some (hexCodesBytes ds) else none
  | none => none

/-- `address` (chain.py:48-51): a string whose lower-cased form matches `0x[0-9a-f]{40}`; the
result is the lower-cased string itself, as ASCII bytes (`Spec.addressOf`). -/
def address (v : JsonDoc) : Option (List UInt8) :=
  match hexDigitsOf (some 40) v with
  | some ds => if ds.length = 40 then some ((0x30 :: 0x78 :: ds).map (fun c => c.toUInt8)) else none
  | none => none

/-- One code point of a string read as `0x` then any number of hexadecimal digits: the number
of code points read so far. -/
def dataStep (k : Nat) (c : Nat) : Option Nat :=
  let l := lowerCode c
  if k = 0 then (if l = 0x30 then some 1 else none)
  else if k = 1 then (if l = 0x78 then some 2 else none)
  else if isHexCode l = true then some (k + 1)
  else none

/-- The number of bytes of a string that `data` accepts (`0x` and an even number of hexadecimal
digits), checked in place without decoding it: what `Listed.signed` reads of a long `input`. -/
def dataLength (v : JsonDoc) : Option Nat :=
  match v.foldStr dataStep 0 with
  | some k => if 2 ≤ k ∧ (k - 2) % 2 = 0 then some ((k - 2) / 2) else none
  | none => none

/-- `data` (chain.py:42-45): a string whose lower-cased form matches `0x(?:[0-9a-f]{2})*`, as
bytes (`Spec.dataOf`). It builds the list of every byte: the checker calls it only on an `input`
that `dataLength` measured short (at most 512 bytes). -/
def data (v : JsonDoc) : Option (List UInt8) :=
  match hexDigitsOf none v with
  | some ds => if ds.length % 2 = 0 then some (hexCodesBytes ds) else none
  | none => none

/-! ## The keys that chain.py reads (ASCII, one byte per code point) -/

/-- `transactions` -/
def kTransactions : List UInt8 := [116, 114, 97, 110, 115, 97, 99, 116, 105, 111, 110, 115]
/-- `number` -/
def kNumber : List UInt8 := [110, 117, 109, 98, 101, 114]
/-- `hash` -/
def kHash : List UInt8 := [104, 97, 115, 104]
/-- `timestamp` -/
def kTimestamp : List UInt8 := [116, 105, 109, 101, 115, 116, 97, 109, 112]
/-- `baseFeePerGas` -/
def kBaseFeePerGas : List UInt8 := [98, 97, 115, 101, 70, 101, 101, 80, 101, 114, 71, 97, 115]
/-- `from` -/
def kFrom : List UInt8 := [102, 114, 111, 109]
/-- `nonce` -/
def kNonce : List UInt8 := [110, 111, 110, 99, 101]
/-- `type` -/
def kType : List UInt8 := [116, 121, 112, 101]
/-- `transactionHash` -/
def kTransactionHash : List UInt8 := [116, 114, 97, 110, 115, 97, 99, 116, 105, 111, 110, 72, 97, 115, 104]
/-- `status` -/
def kStatus : List UInt8 := [115, 116, 97, 116, 117, 115]
/-- `blockNumber` -/
def kBlockNumber : List UInt8 := [98, 108, 111, 99, 107, 78, 117, 109, 98, 101, 114]
/-- `blockHash` -/
def kBlockHash : List UInt8 := [98, 108, 111, 99, 107, 72, 97, 115, 104]
/-- `transactionIndex` -/
def kTransactionIndex : List UInt8 := [116, 114, 97, 110, 115, 97, 99, 116, 105, 111, 110, 73, 110, 100, 101, 120]
/-- `gasUsed` -/
def kGasUsed : List UInt8 := [103, 97, 115, 85, 115, 101, 100]
/-- `effectiveGasPrice` -/
def kEffectiveGasPrice : List UInt8 := [101, 102, 102, 101, 99, 116, 105, 118, 101, 71, 97, 115, 80, 114, 105, 99, 101]
/-- `accessList` -/
def kAccessList : List UInt8 := [97, 99, 99, 101, 115, 115, 76, 105, 115, 116]
/-- `address` -/
def kAddress : List UInt8 := [97, 100, 100, 114, 101, 115, 115]
/-- `storageKeys` -/
def kStorageKeys : List UInt8 := [115, 116, 111, 114, 97, 103, 101, 75, 101, 121, 115]
/-- `chainId` -/
def kChainId : List UInt8 := [99, 104, 97, 105, 110, 73, 100]
/-- `maxPriorityFeePerGas` -/
def kMaxPriorityFeePerGas : List UInt8 := [109, 97, 120, 80, 114, 105, 111, 114, 105, 116, 121, 70, 101, 101, 80, 101, 114, 71, 97, 115]
/-- `maxFeePerGas` -/
def kMaxFeePerGas : List UInt8 := [109, 97, 120, 70, 101, 101, 80, 101, 114, 71, 97, 115]
/-- `gas` -/
def kGas : List UInt8 := [103, 97, 115]
/-- `to` -/
def kTo : List UInt8 := [116, 111]
/-- `value` -/
def kValue : List UInt8 := [118, 97, 108, 117, 101]
/-- `input` -/
def kInput : List UInt8 := [105, 110, 112, 117, 116]
/-- `yParity` -/
def kYParity : List UInt8 := [121, 80, 97, 114, 105, 116, 121]
/-- `v` -/
def kV : List UInt8 := [118]
/-- `r` -/
def kR : List UInt8 := [114]
/-- `s` -/
def kS : List UInt8 := [115]

/-- `quantity(doc.get(key))`: `none` for a missing key (`quantity(None)` fails). -/
def quantityAt (d : JsonDoc) (k : List UInt8) : Option Nat := (d.field k).bind quantity

/-- `hash32(doc.get(key))`. -/
def hash32At (d : JsonDoc) (k : List UInt8) : Option (List UInt8) := (d.field k).bind hash32

/-- `address(doc.get(key))`. -/
def addressAt (d : JsonDoc) (k : List UInt8) : Option (List UInt8) := (d.field k).bind address

/-! ## Blocks, listed transactions, receipts (chain.py:115-151) -/

/-- An entry of a block's list, kept as its slice when `hash32` accepts it (checked while the list
is read; no decoded hash is kept). -/
def hashEntry (x : JsonDoc) : Option JsonDoc := if (hash32 x).isSome then some x else none

/-- `_block` (chain.py:115-123) with `maxTimestamp` (`Spec.blockOf`): `null` is absent; an object
whose `transactions` is a list whose every entry `hash32` accepts, with `number`, `hash`,
`timestamp` at most `maxTimestamp` (beyond it the Python raises: DIS-2), and `baseFeePerGas`
through `quantity` when present and not `null`; anything else is malformed. The list is read with
`mapItems`, each entry checked as it is read (a dense answer fails at its first entry). -/
def readBlock (v : JsonDoc) : Read Block :=
  if v.isNull then .absent
  else
    match v.field kTransactions with
    | some txs =>
      let baseOk : Bool := match v.field kBaseFeePerGas with
        | none => true
        | some b => b.isNull || (quantity b).isSome
      match quantityAt v kNumber, hash32At v kHash, quantityAt v kTimestamp, txs.mapItems hashEntry with
      | some n, some h, some ts, some xs =>
        if baseOk = true ∧ ts ≤ maxTimestamp then .ok ⟨n, h, ts, xs⟩ else .malformed
      | _, _, _, _ => .malformed
    | none => .malformed

/-- The hash at position `i` of a block's list (`block.transactions[i]`, chain.py:122), read from
its slice, if the list has that position. -/
def Block.txAt (b : Block) (i : Nat) : Option (List UInt8) := (b.transactions[i]?).bind hash32

/-- `_listed` (chain.py:126-130) (`Spec.listedOf`): an object with `hash`, `from` (kept lower-cased),
`nonce`, and `type` (0 when the key is missing; a `null` type is malformed); `none` is a malformed
answer. The whole object is kept as its slice, for `signed`. -/
def readListed (v : JsonDoc) : Option Listed :=
  if v.isObject then
    let ty : Option Nat := match v.field kType with
      | none => some 0
      | some t => quantity t
    match hash32At v kHash, addressAt v kFrom, quantityAt v kNonce, ty with
    | some h, some s, some n, some t => some ⟨h, s, n, t, v⟩
    | _, _, _, _ => none
  else none

/-- An entry of a full block's list, kept as its slice when `readListed` accepts it. -/
def listedEntry (x : JsonDoc) : Option JsonDoc := if (readListed x).isSome then some x else none

/-- `_full_block` (chain.py:133-140) with `maxTimestamp` (`Spec.fullBlockOf`): as `readBlock`,
with every entry through `readListed` (whoever sent it) and `baseFeePerGas` not read. -/
def readFullBlock (v : JsonDoc) : Read FullBlock :=
  if v.isNull then .absent
  else
    match v.field kTransactions with
    | some txs =>
      match quantityAt v kNumber, hash32At v kHash, quantityAt v kTimestamp, txs.mapItems listedEntry with
      | some n, some h, some ts, some xs => if ts ≤ maxTimestamp then .ok ⟨n, h, ts, xs⟩ else .malformed
      | _, _, _, _ => .malformed
    | none => .malformed

/-- `_receipt` (chain.py:143-151) (`Spec.receiptOf`): `null` is absent; an object with all seven
fields well formed (`transactionHash`, `blockHash` through `hash32`; `status`, `blockNumber`,
`transactionIndex`, `gasUsed`, `effectiveGasPrice` through `quantity`); anything else is
malformed. -/
def readReceipt (v : JsonDoc) : Read Receipt :=
  if v.isNull then .absent
  else if v.isObject then
    match hash32At v kTransactionHash, quantityAt v kStatus, quantityAt v kBlockNumber,
        hash32At v kBlockHash, quantityAt v kTransactionIndex, quantityAt v kGasUsed,
        quantityAt v kEffectiveGasPrice with
    | some tx, some st, some n, some bh, some i, some _, some _ => .ok ⟨st, n, bh, i, tx⟩
    | _, _, _, _, _, _, _ => .malformed
  else .malformed

/-- The fields of a listed type-2 transaction that passed the shape checks of chain.py:77-88 in
the Python's order (`type` 2, `accessList` a list, each entry's `address` and `storageKeys`, then
`chainId`, `maxPriorityFeePerGas`, `maxFeePerGas`, `gas`, `to`, `value`, `input`, the `yParity` or
`v`, `r`, `s`), as `Listed.signed` reads them. The two fields that can be long stay slices of the
answer: `input` (a string that `data` accepts, its digits not decoded) and `accessList` (the array,
every entry checked). `nonce` is the listed `nonce` (chain.py:82, `self.nonce`). -/
structure ListedFields where
  chainId : Nat
  nonce : Nat
  maxPriorityFeePerGas : Nat
  maxFeePerGas : Nat
  gas : Nat
  to : List UInt8
  value : Nat
  input : JsonDoc
  accessList : JsonDoc
  v : Nat
  r : Nat
  s : Nat

/-- What `Listed.signed` gives (chain.py:75-93, with the length test of ethereum.py:99 that the
Python makes after it, in `decode`):
  - `bytes raw`: the signed bytes rebuilt from the node's fields, at most 512 bytes long, whose
    Keccak-256 is the listed hash;
  - `tooLong f` means the signed encoding exceeds 512 bytes. If the type byte, input, access
    list addresses and storage keys alone exceed the limit, the checker skips encoding.
    Otherwise it builds the encoding and checks its actual length before hashing -/
inductive Signed where
  | bytes (raw : List UInt8)
  | tooLong (f : ListedFields)
  | malformed

/-- An access list entry's `storageKeys` as `[... for k in a["storageKeys"]]` iterates it, where
that is cheap (chain.py:80): a list, each key through `hash32`; `""` and `{}`, which hold no key.
A non-empty string is malformed as in the Python (its first character is no hash); `null`, a
number and a Boolean are malformed (`TypeError`); a non-empty object, whose keys Python would
iterate, is malformed under the strict subset (DIS-30). The keys' bytes. -/
def storageKeysOf (k : JsonDoc) : Option (List (List UInt8)) :=
  if k.isArray then k.mapItems hash32
  else if k.isString then (if k.strEq [] then some [] else none)
  else if k.isObject then (k.foldMembers (fun _ _ _ => none) ()).map (fun _ => [])
  else none

/-- The number of keys `storageKeysOf` accepts, counted without keeping them. -/
def storageKeysCount (k : JsonDoc) : Option Nat :=
  if k.isArray then k.foldItems (fun n x => if (hash32 x).isSome then some (n + 1) else none) 0
  else if k.isString then (if k.strEq [] then some 0 else none)
  else if k.isObject then (k.foldMembers (fun _ _ _ => none) ()).map (fun _ => 0)
  else none

/-- An access list entry as chain.py:80 rebuilds it: an object (`a["address"]` raises a
`TypeError` on anything else) with `address` (through `address`, as 20 bytes) and `storageKeys`
(`storageKeysOf`); a missing key raises a `KeyError`: malformed. -/
def accessEntryOf (a : JsonDoc) : Option Transaction.AccessEntry :=
  if a.isObject then
    match addressAt a kAddress, (a.field kStorageKeys).bind storageKeysOf with
    | some ad, some ks => some ⟨hexCodesBytes ((ad.drop 2).map (fun b => b.toNat)), ks⟩
    | _, _ => none
  else none

/-- One access list entry checked in place: the entries and keys counted so far, plus this
entry's (`accessEntryOf`'s tests, without keeping the keys). -/
def accessCountStep (st : Nat × Nat) (a : JsonDoc) : Option (Nat × Nat) :=
  if a.isObject then
    match addressAt a kAddress, (a.field kStorageKeys).bind storageKeysCount with
    | some _, some nk => some (st.1 + 1, st.2 + nk)
    | _, _ => none
  else none

/-- The shape checks of chain.py:77-88 on a listed transaction, in place: `type` 2, `accessList` a
list whose entries pass (counted: entries, keys), then `chainId`, `maxPriorityFeePerGas`,
`maxFeePerGas`, `gas` (quantities), `to` (an address, as 20 bytes), `value`, `input` (`data`,
measured: its number of bytes), `yParity` when present and not `null`, else `v`, then `r` and `s`
(quantities). Every failure is malformed (a failed shape check, a `KeyError` or a `TypeError`),
so their order does not matter. The fields, the length of `input`, and the counts of the access
list's entries and keys. -/
def listedShape (l : Listed) : Option (ListedFields × Nat × Nat × Nat) :=
  let d := l.doc
  if l.type ≠ 2 then none
  else
    match d.field kAccessList with
    | none => none
    | some al =>
      match al.foldItems accessCountStep (0, 0), d.field kInput with
      | some (ne, nk), some inp =>
        let vDoc : Option JsonDoc := match d.field kYParity with
          | some y => if y.isNull then d.field kV else some y
          | none => d.field kV
        match quantityAt d kChainId, quantityAt d kMaxPriorityFeePerGas, quantityAt d kMaxFeePerGas,
            quantityAt d kGas, addressAt d kTo, quantityAt d kValue, dataLength inp, vDoc.bind quantity,
            quantityAt d kR, quantityAt d kS with
        | some cid, some tip, some fee, some gas, some to, some val, some nIn, some v, some r, some s =>
          some (⟨cid, l.nonce, tip, fee, gas, hexCodesBytes ((to.drop 2).map (fun b => b.toNat)), val, inp, al,
            v, r, s⟩, nIn, ne, nk)
        | _, _, _, _, _, _, _, _, _, _ => none
      | _, _ => none

/-- Decode `input` and the access list once their combined data and the type byte fit
within 512 bytes. The complete encoding may still exceed that limit. -/
def listedTxFields (f : ListedFields) : Option Transaction.TxFields :=
  match data f.input, f.accessList.mapItems accessEntryOf with
  | some inp, some al =>
    some ⟨f.chainId, f.nonce, f.maxPriorityFeePerGas, f.maxFeePerGas, f.gas, f.to, f.value, inp, al, f.v, f.r, f.s⟩
  | _, _ => none

/-- `Listed.signed` (chain.py:75-93) with the length test of ethereum.py:99 (see `Signed`), in this
order: the shape checks (`listedShape`; malformed); `r` or `s` zero, where `encode_signed` raises
(eth-account refuses an unsigned transaction; ethereum.py:123-126): malformed; the length: the
encoding holds every byte of `input`, 20 bytes of each access list address and 32 of each key, so
when these with the type byte pass 512 it is too long, decided from the counts without building
it; else the bytes `2 :: Rlp.encode (itemOfTx f)` are built (each piece short) and are too long if
they pass 512; last, their Keccak-256 against the listed hash (another hash: malformed). An access
list entry's `storageKeys` is read as `storageKeysOf` says (DIS-30 for a non-empty object). -/
def Listed.signed (l : Listed) : Signed :=
  match listedShape l with
  | none => .malformed
  | some (f, nIn, ne, nk) =>
    if f.r = 0 ∨ f.s = 0 then .malformed
    else if 512 < 1 + nIn + 20 * ne + 32 * nk then .tooLong f
    else
      match listedTxFields f with
      | none => .malformed  -- not reached: `listedShape` checked every piece
      | some tf =>
        let raw : List UInt8 := 2 :: Rlp.encode (Transaction.itemOfTx tf)
        if 512 < raw.length then .tooLong f
        else if Keccak.keccak256 raw = l.hash then .bytes raw
        else .malformed

/-- Whether a reader refused the result. -/
def Read.isMalformed {α : Type} : Read α → Bool
  | .malformed => true
  | _ => false

/-- Whether a result fails the shape check of the question it answers (chain.py:174-190):
`eth_chainId` and `eth_getTransactionCount` through `quantity` (so `null` fails), a block through
`readBlock`, a full block through `readFullBlock`, a receipt through `readReceipt`. -/
def malformedFor (q : Question) (v : JsonDoc) : Bool :=
  match q with
  | .chainId => (quantity v).isNone
  | .nonce _ => (quantity v).isNone
  | .block _ full => if full then (readFullBlock v).isMalformed else (readBlock v).isMalformed
  | .receipt _ => (readReceipt v).isMalformed

end Checker.Chain
