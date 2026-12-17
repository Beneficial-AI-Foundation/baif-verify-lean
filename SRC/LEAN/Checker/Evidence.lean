module

prelude
public import Init.Data.List.Basic
public import Init.Data.UInt.Basic
public import Init.Data.ByteArray.Basic
public import Checker.Types
public import Checker.Api
public import Checker.Json
public import Checker.Outcome
public import Checker.Time
public import Checker.Cli

@[expose] public section

namespace Checker

namespace Ev

/-- A field of a model: its camelCase alias and its own snake_case name (the same bytes for a
one-word field), ASCII (`Spec.FieldName`). -/
structure Fld where
  camel : List UInt8
  snake : List UInt8

/-! ## The names -/

/-- `packageKind`, `package_kind`. -/
def fPackageKind : Fld :=
  ⟨[0x70, 0x61, 0x63, 0x6B, 0x61, 0x67, 0x65, 0x4B, 0x69, 0x6E, 0x64],
   [0x70, 0x61, 0x63, 0x6B, 0x61, 0x67, 0x65, 0x5F, 0x6B, 0x69, 0x6E, 0x64]⟩
/-- `protocol`. -/
def fProtocol : Fld := ⟨[0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C], [0x70, 0x72, 0x6F, 0x74, 0x6F, 0x63, 0x6F, 0x6C]⟩
/-- `commitmentDomain`, `commitment_domain`. -/
def fCommitmentDomain : Fld :=
  ⟨[0x63, 0x6F, 0x6D, 0x6D, 0x69, 0x74, 0x6D, 0x65, 0x6E, 0x74, 0x44, 0x6F, 0x6D, 0x61, 0x69, 0x6E],
   [0x63, 0x6F, 0x6D, 0x6D, 0x69, 0x74, 0x6D, 0x65, 0x6E, 0x74, 0x5F, 0x64, 0x6F, 0x6D, 0x61, 0x69, 0x6E]⟩
/-- `documentSha256`, `document_sha256`. -/
def fDocumentSha256 : Fld :=
  ⟨[0x64, 0x6F, 0x63, 0x75, 0x6D, 0x65, 0x6E, 0x74, 0x53, 0x68, 0x61, 0x32, 0x35, 0x36],
   [0x64, 0x6F, 0x63, 0x75, 0x6D, 0x65, 0x6E, 0x74, 0x5F, 0x73, 0x68, 0x61, 0x32, 0x35, 0x36]⟩
/-- `opening`. -/
def fOpening : Fld := ⟨[0x6F, 0x70, 0x65, 0x6E, 0x69, 0x6E, 0x67], [0x6F, 0x70, 0x65, 0x6E, 0x69, 0x6E, 0x67]⟩
/-- `commitment`. -/
def fCommitment : Fld := ⟨[0x63, 0x6F, 0x6D, 0x6D, 0x69, 0x74, 0x6D, 0x65, 0x6E, 0x74], [0x63, 0x6F, 0x6D, 0x6D, 0x69, 0x74, 0x6D, 0x65, 0x6E, 0x74]⟩
/-- `network`. -/
def fNetwork : Fld := ⟨[0x6E, 0x65, 0x74, 0x77, 0x6F, 0x72, 0x6B], [0x6E, 0x65, 0x74, 0x77, 0x6F, 0x72, 0x6B]⟩
/-- `transaction`. -/
def fTransaction : Fld := ⟨[0x74, 0x72, 0x61, 0x6E, 0x73, 0x61, 0x63, 0x74, 0x69, 0x6F, 0x6E], [0x74, 0x72, 0x61, 0x6E, 0x73, 0x61, 0x63, 0x74, 0x69, 0x6F, 0x6E]⟩
/-- `inclusion`. -/
def fInclusion : Fld := ⟨[0x69, 0x6E, 0x63, 0x6C, 0x75, 0x73, 0x69, 0x6F, 0x6E], [0x69, 0x6E, 0x63, 0x6C, 0x75, 0x73, 0x69, 0x6F, 0x6E]⟩
/-- `finality`. -/
def fFinality : Fld := ⟨[0x66, 0x69, 0x6E, 0x61, 0x6C, 0x69, 0x74, 0x79], [0x66, 0x69, 0x6E, 0x61, 0x6C, 0x69, 0x74, 0x79]⟩
/-- `otherAttempts`, `other_attempts`. -/
def fOtherAttempts : Fld :=
  ⟨[0x6F, 0x74, 0x68, 0x65, 0x72, 0x41, 0x74, 0x74, 0x65, 0x6D, 0x70, 0x74, 0x73],
   [0x6F, 0x74, 0x68, 0x65, 0x72, 0x5F, 0x61, 0x74, 0x74, 0x65, 0x6D, 0x70, 0x74, 0x73]⟩
/-- `generatedAt`, `generated_at`. -/
def fGeneratedAt : Fld :=
  ⟨[0x67, 0x65, 0x6E, 0x65, 0x72, 0x61, 0x74, 0x65, 0x64, 0x41, 0x74],
   [0x67, 0x65, 0x6E, 0x65, 0x72, 0x61, 0x74, 0x65, 0x64, 0x5F, 0x61, 0x74]⟩
/-- `name`. -/
def fName : Fld := ⟨[0x6E, 0x61, 0x6D, 0x65], [0x6E, 0x61, 0x6D, 0x65]⟩
/-- `chainId`, `chain_id`. -/
def fChainId : Fld :=
  ⟨[0x63, 0x68, 0x61, 0x69, 0x6E, 0x49, 0x64],
   [0x63, 0x68, 0x61, 0x69, 0x6E, 0x5F, 0x69, 0x64]⟩
/-- `genesisHash`, `genesis_hash`. -/
def fGenesisHash : Fld :=
  ⟨[0x67, 0x65, 0x6E, 0x65, 0x73, 0x69, 0x73, 0x48, 0x61, 0x73, 0x68],
   [0x67, 0x65, 0x6E, 0x65, 0x73, 0x69, 0x73, 0x5F, 0x68, 0x61, 0x73, 0x68]⟩
/-- `raw`. -/
def fRaw : Fld := ⟨[0x72, 0x61, 0x77], [0x72, 0x61, 0x77]⟩
/-- `hash`. -/
def fHash : Fld := ⟨[0x68, 0x61, 0x73, 0x68], [0x68, 0x61, 0x73, 0x68]⟩
/-- `sender`. -/
def fSender : Fld := ⟨[0x73, 0x65, 0x6E, 0x64, 0x65, 0x72], [0x73, 0x65, 0x6E, 0x64, 0x65, 0x72]⟩
/-- `nonce`. -/
def fNonce : Fld := ⟨[0x6E, 0x6F, 0x6E, 0x63, 0x65], [0x6E, 0x6F, 0x6E, 0x63, 0x65]⟩
/-- `blockNumber`, `block_number`. -/
def fBlockNumber : Fld :=
  ⟨[0x62, 0x6C, 0x6F, 0x63, 0x6B, 0x4E, 0x75, 0x6D, 0x62, 0x65, 0x72],
   [0x62, 0x6C, 0x6F, 0x63, 0x6B, 0x5F, 0x6E, 0x75, 0x6D, 0x62, 0x65, 0x72]⟩
/-- `blockHash`, `block_hash`. -/
def fBlockHash : Fld :=
  ⟨[0x62, 0x6C, 0x6F, 0x63, 0x6B, 0x48, 0x61, 0x73, 0x68],
   [0x62, 0x6C, 0x6F, 0x63, 0x6B, 0x5F, 0x68, 0x61, 0x73, 0x68]⟩
/-- `transactionIndex`, `transaction_index`. -/
def fTransactionIndex : Fld :=
  ⟨[0x74, 0x72, 0x61, 0x6E, 0x73, 0x61, 0x63, 0x74, 0x69, 0x6F, 0x6E, 0x49, 0x6E, 0x64, 0x65, 0x78],
   [0x74, 0x72, 0x61, 0x6E, 0x73, 0x61, 0x63, 0x74, 0x69, 0x6F, 0x6E, 0x5F, 0x69, 0x6E, 0x64, 0x65, 0x78]⟩
/-- `blockTime`, `block_time`. -/
def fBlockTime : Fld :=
  ⟨[0x62, 0x6C, 0x6F, 0x63, 0x6B, 0x54, 0x69, 0x6D, 0x65],
   [0x62, 0x6C, 0x6F, 0x63, 0x6B, 0x5F, 0x74, 0x69, 0x6D, 0x65]⟩
/-- `gasUsed`, `gas_used`. -/
def fGasUsed : Fld :=
  ⟨[0x67, 0x61, 0x73, 0x55, 0x73, 0x65, 0x64],
   [0x67, 0x61, 0x73, 0x5F, 0x75, 0x73, 0x65, 0x64]⟩
/-- `effectiveGasPrice`, `effective_gas_price`. -/
def fEffectiveGasPrice : Fld :=
  ⟨[0x65, 0x66, 0x66, 0x65, 0x63, 0x74, 0x69, 0x76, 0x65, 0x47, 0x61, 0x73, 0x50, 0x72, 0x69, 0x63, 0x65],
   [0x65, 0x66, 0x66, 0x65, 0x63, 0x74, 0x69, 0x76, 0x65, 0x5F, 0x67, 0x61, 0x73, 0x5F, 0x70, 0x72, 0x69, 0x63, 0x65]⟩
/-- `finalizedBlockNumber`, `finalized_block_number`. -/
def fFinalizedBlockNumber : Fld :=
  ⟨[0x66, 0x69, 0x6E, 0x61, 0x6C, 0x69, 0x7A, 0x65, 0x64, 0x42, 0x6C, 0x6F, 0x63, 0x6B, 0x4E, 0x75, 0x6D, 0x62, 0x65, 0x72],
   [0x66, 0x69, 0x6E, 0x61, 0x6C, 0x69, 0x7A, 0x65, 0x64, 0x5F, 0x62, 0x6C, 0x6F, 0x63, 0x6B, 0x5F, 0x6E, 0x75, 0x6D, 0x62, 0x65, 0x72]⟩
/-- `finalizedBlockHash`, `finalized_block_hash`. -/
def fFinalizedBlockHash : Fld :=
  ⟨[0x66, 0x69, 0x6E, 0x61, 0x6C, 0x69, 0x7A, 0x65, 0x64, 0x42, 0x6C, 0x6F, 0x63, 0x6B, 0x48, 0x61, 0x73, 0x68],
   [0x66, 0x69, 0x6E, 0x61, 0x6C, 0x69, 0x7A, 0x65, 0x64, 0x5F, 0x62, 0x6C, 0x6F, 0x63, 0x6B, 0x5F, 0x68, 0x61, 0x73, 0x68]⟩
/-- `checkedAt`, `checked_at`. -/
def fCheckedAt : Fld :=
  ⟨[0x63, 0x68, 0x65, 0x63, 0x6B, 0x65, 0x64, 0x41, 0x74],
   [0x63, 0x68, 0x65, 0x63, 0x6B, 0x65, 0x64, 0x5F, 0x61, 0x74]⟩
/-- `providers`. -/
def fProviders : Fld := ⟨[0x70, 0x72, 0x6F, 0x76, 0x69, 0x64, 0x65, 0x72, 0x73], [0x70, 0x72, 0x6F, 0x76, 0x69, 0x64, 0x65, 0x72, 0x73]⟩
/-- `outcome`. -/
def fOutcome : Fld := ⟨[0x6F, 0x75, 0x74, 0x63, 0x6F, 0x6D, 0x65], [0x6F, 0x75, 0x74, 0x63, 0x6F, 0x6D, 0x65]⟩
/-- `baif-timestamp-ethereum-v1`. -/
def tProtocol : List UInt8 :=
  [0x62, 0x61, 0x69, 0x66, 0x2D, 0x74, 0x69, 0x6D, 0x65, 0x73, 0x74, 0x61, 0x6D, 0x70, 0x2D, 0x65,
   0x74, 0x68, 0x65, 0x72, 0x65, 0x75, 0x6D, 0x2D, 0x76, 0x31]
/-- `424149462d54494d455354414d502f636f6d6d69746d656e742f763100`. -/
def tDomain : List UInt8 :=
  [0x34, 0x32, 0x34, 0x31, 0x34, 0x39, 0x34, 0x36, 0x32, 0x64, 0x35, 0x34, 0x34, 0x39, 0x34, 0x64,
   0x34, 0x35, 0x35, 0x33, 0x35, 0x34, 0x34, 0x31, 0x34, 0x64, 0x35, 0x30, 0x32, 0x66, 0x36, 0x33,
   0x36, 0x66, 0x36, 0x64, 0x36, 0x64, 0x36, 0x39, 0x37, 0x34, 0x36, 0x64, 0x36, 0x35, 0x36, 0x65,
   0x37, 0x34, 0x32, 0x66, 0x37, 0x36, 0x33, 0x31, 0x30, 0x30]
/-- `replaced`. -/
def tReplaced : List UInt8 := [0x72, 0x65, 0x70, 0x6C, 0x61, 0x63, 0x65, 0x64]
/-- `failed`. -/
def tFailed : List UInt8 := [0x66, 0x61, 0x69, 0x6C, 0x65, 0x64]
/-- `pending`. -/
def tPending : List UInt8 := [0x70, 0x65, 0x6E, 0x64, 0x69, 0x6E, 0x67]
/-- `unknown`. -/
def tUnknown : List UInt8 := [0x75, 0x6E, 0x6B, 0x6E, 0x6F, 0x77, 0x6E]
/-- `evidence`. -/
def tEvidence : List UInt8 := [0x65, 0x76, 0x69, 0x64, 0x65, 0x6E, 0x63, 0x65]
/-- `evidence_before_finality`. -/
def tBeforeFinality : List UInt8 :=
  [0x65, 0x76, 0x69, 0x64, 0x65, 0x6E, 0x63, 0x65, 0x5F, 0x62, 0x65, 0x66, 0x6F, 0x72, 0x65, 0x5F,
   0x66, 0x69, 0x6E, 0x61, 0x6C, 0x69, 0x74, 0x79]
/-- `pending_record_backup`. -/
def tBackup : List UInt8 :=
  [0x70, 0x65, 0x6E, 0x64, 0x69, 0x6E, 0x67, 0x5F, 0x72, 0x65, 0x63, 0x6F, 0x72, 0x64, 0x5F, 0x62,
   0x61, 0x63, 0x6B, 0x75, 0x70]
/-- `network`. -/
def kNetwork : List UInt8 := [0x6E, 0x65, 0x74, 0x77, 0x6F, 0x72, 0x6B]
/-- `chainId`. -/
def kChainId : List UInt8 := [0x63, 0x68, 0x61, 0x69, 0x6E, 0x49, 0x64]
/-- `signers`. -/
def kSigners : List UInt8 := [0x73, 0x69, 0x67, 0x6E, 0x65, 0x72, 0x73]
/-- `address`. -/
def kAddress : List UInt8 := [0x61, 0x64, 0x64, 0x72, 0x65, 0x73, 0x73]
/-- `activeFrom`. -/
def kActiveFrom : List UInt8 := [0x61, 0x63, 0x74, 0x69, 0x76, 0x65, 0x46, 0x72, 0x6F, 0x6D]
/-- `-0`. -/
def tMinusZero : List UInt8 := [0x2D, 0x30]
/-- `0`. -/
def tZero : List UInt8 := [0x30]

/-! ## Values (protocol.py:25-28 and the fields' constraints) -/

/-- A lower-case hexadecimal digit, as a code point (`Spec.isHexLower`). -/
def isHexLowerC (c : Nat) : Bool := (0x30 ≤ c && c ≤ 0x39) || (0x61 ≤ c && c ≤ 0x66)

/-- An ASCII digit, as a code point (`Spec.isDigitC`). -/
def isDigitC (c : Nat) : Bool := 0x30 ≤ c && c ≤ 0x39

/-- The value of a lower-case hexadecimal digit (`Spec.hexDigitVal`). -/
def hexVal (c : Nat) : Nat := if c ≤ 0x39 then c - 0x30 else c - 0x61 + 10

/-- The bytes of lower-case hexadecimal digits, two per byte (`Spec.hexBytesOf`), in front of
the reversed `acc`. A loop. -/
def hexPairs : List UInt8 → List Nat → List UInt8
  | acc, a :: b :: rest => hexPairs (UInt8.ofNat (16 * hexVal a + hexVal b) :: acc) rest
  | acc, _ => acc.reverse

/-- The bytes of ASCII code points (`Spec.asciiOf`). -/
def asciiOf (cs : List Nat) : List UInt8 := cs.map (fun c => UInt8.ofNat c)

/-- The code points of a string value of at most `n` code points; `none` for a longer string or
a value that is no string. -/
def strMax (v : JsonDoc) (n : Nat) : Option (List Nat) :=
  match v.foldStr (fun (st : List Nat × Nat) c => if st.2 < n then some (c :: st.1, st.2 + 1) else none)
      ([], 0) with
  | some st => some st.1.reverse
  | none => none

/-- `_HEX32`, `^[0-9a-f]{64}$`: the 32 bytes (`Spec.hex32Text`). -/
def hex32 (v : JsonDoc) : Option (List UInt8) :=
  match strMax v 64 with
  | some cs => if cs.length == 64 && cs.all isHexLowerC then some (hexPairs [] cs) else none
  | none => none

/-- `_ETH_HASH`, `^0x[0-9a-f]{64}$`: the 32 bytes (`Spec.ethHashText`). -/
def ethHash (v : JsonDoc) : Option (List UInt8) :=
  match strMax v 66 with
  | some (0x30 :: 0x78 :: cs) => if cs.length == 64 && cs.all isHexLowerC then some (hexPairs [] cs) else none
  | _ => none

/-- `_ADDRESS`, `^0x[0-9a-fA-F]{40}$`: the text as written (`Spec.addressText`). -/
def address (v : JsonDoc) : Option (List UInt8) :=
  match strMax v 42 with
  | some (0x30 :: 0x78 :: cs) =>
    if cs.length == 40 && cs.all (fun c => isHexLowerC (Cli.lowerC c)) then some (asciiOf (0x30 :: 0x78 :: cs))
    else none
  | _ => none

/-- `raw`, `^0x02[0-9a-f]+$` and at most 1024 code points: the digits after `0x`
(`Spec.rawText`). -/
def raw (v : JsonDoc) : Option (List UInt8) :=
  match strMax v 1024 with
  | some (0x30 :: 0x78 :: 0x30 :: 0x32 :: cs) =>
    if cs != [] && cs.all isHexLowerC then some (asciiOf (0x30 :: 0x32 :: cs)) else none
  | _ => none

/-- `_QUANTITY`, `^(0|[1-9][0-9]*)$`, of any length: the text's bytes (`Spec.quantityText`). -/
def quantity (v : JsonDoc) : Option (List UInt8) :=
  match v.foldStr (fun (acc : List UInt8) c => if isDigitC c then some (UInt8.ofNat c :: acc) else none) [] with
  | some acc =>
    match acc.reverse with
    | [] => none
    | [0x30] => some [0x30]
    | d :: ds => if d == 0x30 then none else some (d :: ds)
  | none => none

/-- A date in the one form of `timeOf`. -/
def date (v : JsonDoc) : Option StatedTime :=
  match strMax v (Time.dateMax + 1) with
  | some cs => Time.timeOf cs
  | none => none

/-- `network.name`: 1 to 40 code points, none a lone surrogate (`Spec.nameOk`). -/
def nameOk (v : JsonDoc) : Bool :=
  match strMax v 40 with
  | some cs => cs != [] && cs.all (fun c => c < 0xD800 || 0xE000 ≤ c)
  | none => false

/-- `package_kind` (`Spec.kindOf`). -/
def kindOf (v : JsonDoc) : Option PackageKind :=
  if v.strEq tEvidence then some .evidence
  else if v.strEq tBeforeFinality then some .evidenceBeforeFinality
  else if v.strEq tBackup then some .pendingRecordBackup
  else none

/-- `AttemptSummary.outcome`. -/
def outcomeOk (v : JsonDoc) : Bool :=
  v.strEq tReplaced || v.strEq tFailed || v.strEq tPending || v.strEq tUnknown

/-- `providers`: 1 to 4 strings (any strings, a lone surrogate included). -/
def providersOk (v : JsonDoc) : Bool :=
  match v.foldItems (fun (n : Nat) p => if p.isString && n < 4 then some (n + 1) else none) 0 with
  | some n => v.isArray && 1 ≤ n
  | none => false

/-! ## Fields of an object (`Spec.hasKey`, `fieldVal`, `keysOk`, `optField`, `fixedOk`) -/

/-- Whether the object holds the key `k`. -/
def hasKey (d : JsonDoc) (k : List UInt8) : Bool := (d.field k).isSome

/-- The key a field is read by and its value: the last member under its alias, else the last
under its own name; `none` when neither is there. -/
def keyed (d : JsonDoc) (f : Fld) : Option (List UInt8 × JsonDoc) :=
  match d.field f.camel with
  | some v => some (f.camel, v)
  | none =>
    match d.field f.snake with
    | some v => some (f.snake, v)
    | none => none

/-- The value of a field (`Spec.fieldVal`). -/
def fieldVal (d : JsonDoc) (f : Fld) : Option JsonDoc :=
  match keyed d f with
  | some kv => some kv.2
  | none => none

/-- The keys a model allows in the object `d`, in front of `acc`: each field's alias, and its own
name when the alias is not there. A loop over the fields. -/
def allowedLoop (d : JsonDoc) : List (List UInt8) → List Fld → List (List UInt8)
  | acc, [] => acc
  | acc, f :: fs => allowedLoop d (if hasKey d f.camel then f.camel :: acc else f.camel :: f.snake :: acc) fs

/-- `extra="forbid"` (`Spec.keysOk`): every key of `d` is an allowed one. -/
def keysOk (d : JsonDoc) (fs : List Fld) : Bool :=
  let al := allowedLoop d [] fs
  (d.foldMembers (fun (u : Unit) k _ => if al.any (fun a => k.strEq a) then some u else none) ()).isSome

/-- An optional field (`Spec.optField`): absent or `null` is `some none`; else the value read by
`r`, or `none`. -/
def optField {α : Type} (d : JsonDoc) (f : Fld) (r : JsonDoc → Option α) : Option (Option α) :=
  match fieldVal d f with
  | none => some none
  | some x =>
    if x.isNull then some none
    else
      match r x with
      | some a => some (some a)
      | none => none

/-- A field with a fixed value and that value as default (`Spec.fixedOk`). -/
def fixedOk (d : JsonDoc) (f : Fld) (s : List UInt8) : Bool :=
  match fieldVal d f with
  | none => true
  | some x => x.strEq s

/-- A required field read by `r` (`(fieldVal kvs f).bind r`). -/
def req {α : Type} (d : JsonDoc) (f : Fld) (r : JsonDoc → Option α) : Option α :=
  match fieldVal d f with
  | some x => r x
  | none => none

/-- A required field tested by `p` (`(fieldVal kvs f).any p`). -/
def reqOk (d : JsonDoc) (f : Fld) (p : JsonDoc → Bool) : Bool :=
  match fieldVal d f with
  | some x => p x
  | none => false

/-! ## The models (`Spec.networkOf` ... `Spec.evidenceOf`) -/

/-- `Network`'s fields, in its order. -/
def networkFields : List Fld := [fName, fChainId, fGenesisHash]
/-- `SignedTransaction`'s fields. -/
def txFields : List Fld := [fRaw, fHash, fSender, fNonce]
/-- `Inclusion`'s fields. -/
def inclusionFields : List Fld := [fBlockNumber, fBlockHash, fTransactionIndex, fBlockTime, fGasUsed, fEffectiveGasPrice]
/-- `FinalityObservation`'s fields. -/
def finalityFields : List Fld := [fFinalizedBlockNumber, fFinalizedBlockHash, fCheckedAt, fProviders]
/-- `AttemptSummary`'s fields. -/
def attemptFields : List Fld := [fTransaction, fOutcome]
/-- `Receipt`'s fields (`Spec.receiptFields`). -/
def receiptFields : List Fld :=
  [fPackageKind, fProtocol, fCommitmentDomain, fDocumentSha256, fOpening, fCommitment, fNetwork, fTransaction,
   fInclusion, fFinality, fOtherAttempts, fGeneratedAt]

/-- `Network` (`Spec.networkOf`). -/
def networkOf (v : JsonDoc) : Option Network :=
  if v.isObject && keysOk v networkFields && reqOk v fName nameOk then
    match req v fChainId quantity, optField v fGenesisHash ethHash with
    | some cid, some g => some { chainId := cid, genesisHash := g }
    | _, _ => none
  else none

/-- `SignedTransaction` (`Spec.signedTxOf`); `nonce` is validated and not kept. -/
def signedTxOf (v : JsonDoc) : Option SignedTx :=
  if v.isObject && keysOk v txFields && (req v fNonce quantity).isSome then
    match req v fRaw raw, req v fHash ethHash, req v fSender address with
    | some r, some h, some s => some { raw := r, hash := h, sender := s }
    | _, _, _ => none
  else none

/-- `Inclusion` (`Spec.inclusionOf`); `gasUsed` and `effectiveGasPrice` validated, not kept. -/
def inclusionOf (v : JsonDoc) : Option Inclusion :=
  if v.isObject && keysOk v inclusionFields && (req v fGasUsed quantity).isSome &&
      (req v fEffectiveGasPrice quantity).isSome then
    match req v fBlockNumber quantity, req v fBlockHash ethHash, req v fTransactionIndex quantity,
        req v fBlockTime date with
    | some n, some h, some i, some t => some { blockNumber := n, blockHash := h, transactionIndex := i, blockTime := t }
    | _, _, _, _ => none
  else none

/-- `FinalityObservation` (`Spec.finalityOk`), validated; only its presence is kept. -/
def finalityOk (v : JsonDoc) : Bool :=
  v.isObject && keysOk v finalityFields && (req v fFinalizedBlockNumber quantity).isSome &&
    (req v fFinalizedBlockHash ethHash).isSome && (req v fCheckedAt date).isSome && reqOk v fProviders providersOk

/-- `AttemptSummary` (`Spec.attemptOf`): the attempt's `transaction.raw` digits after `0x`. -/
def attemptOf (v : JsonDoc) : Option (List UInt8) :=
  if v.isObject && keysOk v attemptFields && reqOk v fOutcome outcomeOk then
    match req v fTransaction signedTxOf with
    | some t => some t.raw
    | none => none
  else none

/-- `other_attempts`: absent is none; an array, each item an attempt; anything else invalid. -/
def attemptsOf (d : JsonDoc) : Option (List (List UInt8)) :=
  match fieldVal d fOtherAttempts with
  | none => some []
  | some x => if x.isArray then x.mapItems attemptOf else none

/-- The finality, as `optField` gives it. -/
def finalityOf (x : JsonDoc) : Option Unit := if finalityOk x then some () else none

/-- `inclusion` is an object with the key `blockNumber` (independent.py:190). -/
def camelBlockNumber (d : JsonDoc) : Bool :=
  match fieldVal d fInclusion with
  | some x => x.isObject && hasKey x fBlockNumber.camel
  | none => false

/-- `Receipt.model_validate` with the Lean's one date form (`Spec.evidenceOf`). -/
def evidenceOf (d : JsonDoc) : Option Evidence :=
  if d.isObject && keysOk d receiptFields && fixedOk d fProtocol tProtocol &&
      fixedOk d fCommitmentDomain tDomain && (req d fGeneratedAt date).isSome then
    match req d fPackageKind kindOf, req d fDocumentSha256 hex32, req d fOpening hex32, req d fCommitment hex32,
        req d fNetwork networkOf, optField d fTransaction signedTxOf, optField d fInclusion inclusionOf,
        optField d fFinality finalityOf, attemptsOf d with
    | some k, some dg, some op, some cm, some nw, some tx, some inc, some fin, some others =>
      if kindMatchesContent k tx.isSome inc.isSome fin.isSome then
        some { kind := k, documentSha256 := dg, opening := op, commitment := cm, network := nw,
               transaction := tx, inclusion := inc, hasFinality := fin.isSome, otherAttempts := others,
               camelKind := hasKey d fPackageKind.camel, camelBlockNumber := camelBlockNumber d }
      else none
    | _, _, _, _, _, _, _, _, _ => none
  else none

/-! ## Where pydantic reports the first error (tested, T4b) -/

/-- The location `p` with one more part. -/
def locAt (p part : List UInt8) : List UInt8 := if p == [] then part else p ++ 0x2E :: part

/-- A key's text as Python prints it (UTF-8; a key reported here holds no lone surrogate). -/
def keyText (k : JsonDoc) : List UInt8 :=
  match k.str? with
  | some cs => Cli.encodeOut [] cs
  | none => []

/-- Whether a key of the object holds a lone surrogate. -/
def surrogateKey (d : JsonDoc) : Bool :=
  (d.foldMembers (fun (u : Unit) k _ =>
    match k.foldStr (fun (w : Unit) c => if 0xD800 ≤ c && c < 0xE000 then none else some w) () with
    | some _ => some u
    | none => none) ()).isNone

/-- The model's own errors: a value that is no object, or an object with a key that holds a
lone surrogate. -/
def modelPre (p : List UInt8) (d : JsonDoc) : Option (List UInt8) :=
  if d.isObject && !surrogateKey d then none else some p

/-- The first key of the object that the model does not allow, in the file's order. -/
def extrasWhere (p : List UInt8) (d : JsonDoc) (fs : List Fld) : Option (List UInt8) :=
  let al := allowedLoop d [] fs
  match d.foldMembers (fun (acc : Option JsonDoc) k _ =>
      match acc with
      | some _ => some acc
      | none => if al.any (fun a => k.strEq a) then some none else some (some k)) none with
  | some (some k) => some (locAt p (keyText k))
  | _ => none

/-- A field whose value `ok` tests: missing (when required) at its alias; else, unless it is a
`null` that the field allows, at the key it was read by when `ok` fails. -/
def leafWhere (p : List UInt8) (d : JsonDoc) (f : Fld) (required nullOk : Bool) (ok : JsonDoc → Bool) :
    Option (List UInt8) :=
  match keyed d f with
  | none => if required then some (locAt p f.camel) else none
  | some (k, v) => if (nullOk && v.isNull) || ok v then none else some (locAt p k)

/-- A field holding a model or a tuple, whose errors `sub` finds below the field's location. -/
def subWhere (p : List UInt8) (d : JsonDoc) (f : Fld) (required nullOk : Bool)
    (sub : List UInt8 → JsonDoc → Option (List UInt8)) : Option (List UInt8) :=
  match keyed d f with
  | none => if required then some (locAt p f.camel) else none
  | some (k, v) => if nullOk && v.isNull then none else sub (locAt p k) v

/-- The first of two possible errors. -/
def orNext (a : Option (List UInt8)) (b : Unit → Option (List UInt8)) : Option (List UInt8) :=
  match a with
  | some x => some x
  | none => b ()

/-- `Network`'s first error. -/
def networkWhere (p : List UInt8) (v : JsonDoc) : Option (List UInt8) :=
  orNext (modelPre p v) fun _ =>
  orNext (leafWhere p v fName true false nameOk) fun _ =>
  orNext (leafWhere p v fChainId true false (fun x => (quantity x).isSome)) fun _ =>
  orNext (leafWhere p v fGenesisHash false true (fun x => (ethHash x).isSome)) fun _ =>
  extrasWhere p v networkFields

/-- `SignedTransaction`'s first error. -/
def txWhere (p : List UInt8) (v : JsonDoc) : Option (List UInt8) :=
  orNext (modelPre p v) fun _ =>
  orNext (leafWhere p v fRaw true false (fun x => (raw x).isSome)) fun _ =>
  orNext (leafWhere p v fHash true false (fun x => (ethHash x).isSome)) fun _ =>
  orNext (leafWhere p v fSender true false (fun x => (address x).isSome)) fun _ =>
  orNext (leafWhere p v fNonce true false (fun x => (quantity x).isSome)) fun _ =>
  extrasWhere p v txFields

/-- `Inclusion`'s first error. -/
def inclusionWhere (p : List UInt8) (v : JsonDoc) : Option (List UInt8) :=
  orNext (modelPre p v) fun _ =>
  orNext (leafWhere p v fBlockNumber true false (fun x => (quantity x).isSome)) fun _ =>
  orNext (leafWhere p v fBlockHash true false (fun x => (ethHash x).isSome)) fun _ =>
  orNext (leafWhere p v fTransactionIndex true false (fun x => (quantity x).isSome)) fun _ =>
  orNext (leafWhere p v fBlockTime true false (fun x => (date x).isSome)) fun _ =>
  orNext (leafWhere p v fGasUsed true false (fun x => (quantity x).isSome)) fun _ =>
  orNext (leafWhere p v fEffectiveGasPrice true false (fun x => (quantity x).isSome)) fun _ =>
  extrasWhere p v inclusionFields

/-- `providers`' first error: `too_long` at the field as soon as a fifth string is read; else
the first item that is no string; else `too_short` for no item; a value that is no array at the
field. -/
def providersWhere (p : List UInt8) (v : JsonDoc) : Option (List UInt8) :=
  if !v.isArray then some p
  else
    match v.foldItems (fun (st : Nat × Nat × Option Nat) x =>
        if x.isString then (if st.2.1 < 4 then some (st.1 + 1, st.2.1 + 1, st.2.2) else none)
        else some (st.1 + 1, st.2.1, match st.2.2 with
                                      | some i => some i
                                      | none => some st.1)) (0, 0, none) with
    | none => some p
    | some (_, _, some i) => some (locAt p (Time.decText i))
    | some (_, n, none) => if n == 0 then some p else none

/-- `FinalityObservation`'s first error. -/
def finalityWhere (p : List UInt8) (v : JsonDoc) : Option (List UInt8) :=
  orNext (modelPre p v) fun _ =>
  orNext (leafWhere p v fFinalizedBlockNumber true false (fun x => (quantity x).isSome)) fun _ =>
  orNext (leafWhere p v fFinalizedBlockHash true false (fun x => (ethHash x).isSome)) fun _ =>
  orNext (leafWhere p v fCheckedAt true false (fun x => (date x).isSome)) fun _ =>
  orNext (subWhere p v fProviders true false providersWhere) fun _ =>
  extrasWhere p v finalityFields

/-- `AttemptSummary`'s first error. -/
def attemptWhere (p : List UInt8) (v : JsonDoc) : Option (List UInt8) :=
  orNext (modelPre p v) fun _ =>
  orNext (subWhere p v fTransaction true false txWhere) fun _ =>
  orNext (leafWhere p v fOutcome true false outcomeOk) fun _ =>
  extrasWhere p v attemptFields

/-- `other_attempts`' first error: a value that is no array at the field, else the first item in
error. -/
def attemptsWhere (p : List UInt8) (v : JsonDoc) : Option (List UInt8) :=
  if !v.isArray then some p
  else
    match v.foldItems (fun (st : Nat × Option (List UInt8)) x =>
        match st.2 with
        | some _ => some st
        | none => some (st.1 + 1, attemptWhere (locAt p (Time.decText st.1)) x)) (0, none) with
    | some (_, r) => r
    | none => none

/-- `Receipt`'s first error; `none` when only the kind rule fails (its location is `""`). -/
def receiptWhere (d : JsonDoc) : Option (List UInt8) :=
  orNext (modelPre [] d) fun _ =>
  orNext (leafWhere [] d fPackageKind true false (fun x => (kindOf x).isSome)) fun _ =>
  orNext (leafWhere [] d fProtocol false false (fun x => x.strEq tProtocol)) fun _ =>
  orNext (leafWhere [] d fCommitmentDomain false false (fun x => x.strEq tDomain)) fun _ =>
  orNext (leafWhere [] d fDocumentSha256 true false (fun x => (hex32 x).isSome)) fun _ =>
  orNext (leafWhere [] d fOpening true false (fun x => (hex32 x).isSome)) fun _ =>
  orNext (leafWhere [] d fCommitment true false (fun x => (hex32 x).isSome)) fun _ =>
  orNext (subWhere [] d fNetwork true false networkWhere) fun _ =>
  orNext (subWhere [] d fTransaction false true txWhere) fun _ =>
  orNext (subWhere [] d fInclusion false true inclusionWhere) fun _ =>
  orNext (subWhere [] d fFinality false true finalityWhere) fun _ =>
  orNext (subWhere [] d fOtherAttempts false false attemptsWhere) fun _ =>
  orNext (leafWhere [] d fGeneratedAt true false (fun x => (date x).isSome)) fun _ =>
  extrasWhere [] d receiptFields

/-! ## The signer history (`Spec.chainIdMatches`, `signerEntry`, `signerStartsOf`) -/

/-- Whether a value is the number written `t`. The text is copied only when its length is `t`'s,
so a long number in the signers file is never copied whole. -/
def isNum (x : JsonDoc) (t : List UInt8) : Bool :=
  x.isNumber && x.stop - x.start == t.length && x.numText? == some t

/-- `str()` of the history's chain id equals the evidence's chain id text (`Spec.chainIdMatches`). -/
def chainIdMatches (x : JsonDoc) (cid : List UInt8) : Bool :=
  x.strEq cid || isNum x cid || (isNum x tMinusZero && cid == tZero)

/-- The string `a` equals the sender in lower case, compared in place. -/
def sameAddress (a : JsonDoc) (sender : List UInt8) : Bool :=
  a.foldStr (fun (rest : List UInt8) c =>
    match rest with
    | b :: r => if Cli.lowerC c == Cli.lowerC b.toNat then some r else none
    | [] => none) sender == some []

/-- One entry of the signer list (`Spec.signerEntry`): `none` for another's address, the start
for the sender's, `none` in `Option` where the Python raises (every such case is
`signers_shape`). -/
def signerEntry (sender : List UInt8) (x : JsonDoc) : Option (Option StatedTime) :=
  if x.isObject then
    match x.field kAddress with
    | some a =>
      if a.isString then
        if sameAddress a sender then
          match x.field kActiveFrom with
          | some t =>
            match date t with
            | some st => some (some st)
            | none => none
          | none => none
        else some none
      else none
    | none => none
  else none

/-- An object with no member. -/
def emptyObject (x : JsonDoc) : Bool := x.isObject && (x.foldMembers (fun (u : Unit) _ _ => none) ()).isSome

/-- The empty string. -/
def emptyString (x : JsonDoc) : Bool := x.isString && (x.foldStr (fun (u : Unit) _ => none) ()).isSome

end Ev

/-- `Receipt.model_validate` on the scanned evidence (protocol.py:67-143): the evidence, or the
first error's location, its parts joined with `.` exactly as independent.py:178 prints them.
The three dates (`inclusion.blockTime`, `generatedAt`, `finality.checkedAt`) are read in the one
form of `Spec.timeOf` (Checker/ChainRequirements.lean); a date in another form, which pydantic may
accept (a number of seconds, a blank or a lower-case `t` as separator,...), makes the file not
evidence at that field. What an accepted file gives is
`Spec.evidenceOf` (`Ev.evidenceOf` follows it field by field); the location, when the file is
refused, is `Ev.receiptWhere`'s (`""` when only the kind rule fails). -/
def validateEvidence (j : JsonDoc) : Except (List UInt8) Evidence :=
  match Ev.evidenceOf j with
  | some e => .ok e
  | none =>
    match Ev.receiptWhere j with
    | some loc => .error loc
    | none => .error []

/-- The signer history as verify uses it (independent.py:89 with:68-74), on the scanned
signers file, for the evidence's `network.chainId` text and `transaction.sender` text
(`Spec.signerStartsOf`).
  - JSON `null` is refused. The command reports it before evidence validation.
  - `.ok (some starts)`: `_signer_starts`: the start times of every entry whose `address` equals
    the sender in lower case, in file order; `[]` when the history's `network.chainId`, through
    `str()`, is not the evidence's chain id;
  - `.error.signersShape` where the Python raises (a value that is not an object where `.get`
    is called, a list entry without `address`, an `address` or `activeFrom` that is no string,
    an `activeFrom` that `datetime.fromisoformat` refuses), in the Python's order of
    evaluation (spec section 4b); also where the sender's `activeFrom` is a date outside the
    one form of `Spec.timeOf`. An `activeFrom` is read only for an entry whose `address` is the sender's, as the
    Python's comprehension reads it.
The run calls it only when a signers file was given and the evidence has a transaction (:89). -/
def signerStarts (s : JsonDoc) (chainId sender : List UInt8) :
    Except Refusal (Option (List StatedTime)) :=
  if s.isNull then .error .signersShape
  else if s.isObject then
    match s.field Ev.kNetwork with
    | none => .ok (some [])
    | some n =>
      if n.isObject then
        if (match n.field Ev.kChainId with
            | some x => Ev.chainIdMatches x chainId
            | none => false) then
          match s.field Ev.kSigners with
          | none => .ok (some [])
          | some xs =>
            if xs.isArray then
              match xs.foldItems (fun (acc : List StatedTime) x =>
                  match Ev.signerEntry sender x with
                  | some (some t) => some (t :: acc)
                  | some none => some acc
                  | none => none) [] with
              | some acc => .ok (some acc.reverse)
              | none => .error .signersShape
            else if Ev.emptyObject xs || Ev.emptyString xs then .ok (some [])
            else .error .signersShape
        else .ok (some [])
      else .error .signersShape
  else .error .signersShape

end Checker
