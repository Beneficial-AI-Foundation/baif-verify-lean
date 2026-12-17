/- Public requirements for the checker. The statements are about the Lean definitions. -/
module

public import CODE.Checker.Types
public import CODE.Checker.Arith
public import CODE.Checker.Sha256
public import CODE.Checker.Protocol
public import CODE.Checker.Outcome
public import CODE.Checker.Frame
public import CODE.Checker.Keccak
public import CODE.Checker.Secp256k1
public import CODE.Checker.Rlp
public import CODE.Checker.Transaction
public import CODE.Checker.Entry
public import PROOF.Checker.TypesLemmas
public import PROOF.Checker.FrameLemmas
public import PROOF.Checker.EntryLemmas
public import PROOF.Checker.RlpLemmas
public import PROOF.Checker.TransactionOrder
import PROOF.Checker.Lemmas
import PROOF.Checker.ProtocolLemmas
import PROOF.Checker.OutcomeLemmas
import PROOF.Checker.KeccakLemmas
import PROOF.Checker.Secp256k1Lemmas
import PROOF.Checker.TransactionLemmas

public section

namespace Checker.Requirements

/-- **R1.1** Parsing the payload of a commitment gives the commitment back. -/
theorem parsePayload_payload (c p : List UInt8) (h : payload c = .ok p) :
    parsePayload p = .ok c :=
  Checker.parsePayload_payload h

/-- **R1.2** Anything that parses is exactly the payload of what it parses to. -/
theorem eq_payload_of_parsePayload (b c : List UInt8) (h : parsePayload b = .ok c) :
    payload c = .ok b :=
  Checker.payload_of_parsePayload h

/-- **R1.3** `payload` succeeds exactly for a commitment of 32 bytes. -/
theorem payload_ok_iff (c : List UInt8) : (∃ p, payload c = .ok p) ↔ c.length = 32 :=
  Checker.payload_ok_iff c

/-- **R1.4** For any other length `payload` refuses with the reason `encoding`. -/
theorem payload_error_iff (c : List UInt8) : payload c = .error .encoding ↔ c.length ≠ 32 :=
  Checker.payload_error_iff c

/-- **R1.5** A payload has 81 bytes. -/
theorem payload_length (c p : List UInt8) (h : payload c = .ok p) : p.length = 81 :=
  Checker.payload_length h

/-- **R1.6** Every byte of a payload is ASCII: below 128. -/
theorem payload_ascii (c p : List UInt8) (h : payload c = .ok p) : ∀ x ∈ p, x < 128 :=
  Checker.payload_ascii h

/-- **R1.7** `parsePayload` refuses with one reason only, `payload`. -/
theorem parsePayload_error (b : List UInt8) (r : EvidenceReason) (h : parsePayload b = .error r) :
    r = .payload :=
  Checker.parsePayload_error h

/-- **R1.8** What parses is a commitment of 32 bytes. -/
theorem length_of_parsePayload (b c : List UInt8) (h : parsePayload b = .ok c) : c.length = 32 :=
  (Checker.payload_ok_iff c).mp ⟨b, Checker.payload_of_parsePayload h⟩

/-- **R2.1** Two different pairs of a digest and an opening with the same commitment give two
different messages with the same `Checker.sha256`: the two preimages. That `Checker.sha256` is
SHA-256, so that the two are a SHA-256 collision, is tested and not proved (Checker/Sha256.lean). -/
theorem collision_of_same_commitment (d o d' o' c : List UInt8)
    (h : commitment d o = .ok c) (h' : commitment d' o' = .ok c) (hne : (d, o) ≠ (d', o')) :
    preimage o d ≠ preimage o' d' ∧ sha256 (preimage o d) = sha256 (preimage o' d') :=
  Checker.collision_of_same_commitment h h' hne

/-- **R2.2** `commitment` succeeds exactly when the digest and the opening have 32 bytes each. -/
theorem commitment_ok_iff (d o : List UInt8) :
    (∃ c, commitment d o = .ok c) ↔ d.length = 32 ∧ o.length = 32 :=
  Checker.commitment_ok_iff d o

/-- **R2.3** Otherwise `commitment` refuses with the reason `encoding`. -/
theorem commitment_error_iff (d o : List UInt8) :
    commitment d o = .error .encoding ↔ ¬(d.length = 32 ∧ o.length = 32) :=
  Checker.commitment_error_iff d o

/-- **R2.4** A commitment has 32 bytes. -/
theorem commitment_length (d o c : List UInt8) (h : commitment d o = .ok c) : c.length = 32 :=
  Checker.commitment_length h

/-- **R3.1** `outcome` gives `pdf_confirmed` or `digest_confirmed` only when a document was
checked and matches, the commitment matches, the chain status is `valid`, the finality is
`finalized` and the evidence is ready. -/
theorem document_confirmed_only_when (r : VerificationResult)
    (h : outcome r = .pdfConfirmed ∨ outcome r = .digestConfirmed) :
    (∃ d, r.document = some d ∧ d.digestMatches = true) ∧ r.commitment.matched = true ∧
      r.chain.status = .valid ∧ r.chain.finality = .finalized ∧ r.evidenceReady = true :=
  Checker.document_confirmed_only_when r h

/-- **R3.2** `outcome` gives `confirmed_no_file` only when no document was checked, the
commitment matches, the chain status is `valid`, the finality is `finalized` and the evidence
is ready. -/
theorem confirmedNoFile_only_when (r : VerificationResult) (h : outcome r = .confirmedNoFile) :
    r.document = none ∧ r.commitment.matched = true ∧ r.chain.status = .valid ∧
      r.chain.finality = .finalized ∧ r.evidenceReady = true :=
  Checker.confirmedNoFile_only_when r h

/-- **R3.3** A checked document that differs gives `mismatch`, whatever the commitment, the
chain result and the readiness of the evidence are. -/
theorem mismatch_of_document_differs (r : VerificationResult) (d : DocumentResult)
    (hd : r.document = some d) (hm : d.digestMatches = false) : outcome r = .mismatch :=
  Checker.mismatch_of_document_differs r d hd hm

/-- **R4.1** A receipt that passes the rule is `evidence` exactly when the transaction, the
inclusion and the finality are all there. -/
theorem evidence_iff_complete (k : PackageKind) (t i f : Bool)
    (h : kindMatchesContent k t i f = true) :
    k = .evidence ↔ (t = true ∧ i = true ∧ f = true) :=
  Checker.evidence_iff_complete k t i f h

/-- **R4.2** A receipt that passes the rule and is `evidence_before_finality` has the
transaction and the inclusion and no finality. This holds as "only when": a
`pending_record_backup` of the same shape passes the rule too (K3, K4). -/
theorem evidenceBeforeFinality_only_when (t i f : Bool)
    (h : kindMatchesContent .evidenceBeforeFinality t i f = true) :
    t = true ∧ i = true ∧ f = false :=
  Checker.evidenceBeforeFinality_only_when t i f h

/-- **R5.1** Whatever `Rlp.decode` accepts, `Rlp.encode` of what it returns gives back the input,
byte for byte. The statement has no hypothesis on the input: the depth bound and the fuel are
inside `decode`. Outside the statement: that `Transaction.decodeTx` calls this `decode` (read
from Checker/Transaction.lean; R5.4 says what `decodeTx` accepts), and that `decode` and
`encode` agree with the Python's RLP (tested, not proved). -/
theorem rlp_encode_of_decode (b : List UInt8) (t : Rlp.Item) (h : Rlp.decode b = some t) :
    Rlp.encode t = b :=
  Checker.Rlp.encode_of_decode b t h

/-- **R5.2** Every item whose lists are nested at most `Rlp.maxDepth` deep (`Rlp.Item.depth`)
and in which every length is below 2^64 (`Rlp.Item.LengthsFit`) is decoded back from its
encoding. So R5.1 does not hold merely because `decode` refuses everything. Outside the
statement: Checker/Rlp.lean defines `maxDepth` as 4, and no requirement states that value; the
Python's RLP decoder accepts deeper nesting, and ethereum.py then refuses with `encoding`, since
its one transaction shape nests at most 4 deep (about the Python, not proved here); rlp 5.0.0
cannot encode a length of 2^64 or more (rlp/codec.py, `length_prefix`: "Length greater than
256**8"). -/
theorem rlp_decode_encode (t : Rlp.Item) (hd : t.depth ≤ Rlp.maxDepth) (hfit : t.LengthsFit) :
    Rlp.decode (Rlp.encode t) = some t :=
  Checker.Rlp.decode_encode t hd hfit

/-- **R5.3** `Rlp.natOf` reads a string as the integer `k` exactly when the string is
`Rlp.natBytes k`. Outside the statement, proved beside it in Checker/RlpLemmas.lean:
`natBytes k` is big-endian (`natOfBytes_natBytes`), `natBytes 0` is the empty string
(`natBytes_zero`), and for `k` above 0 it starts with a byte that is not zero (`natBytes_head`);
so `natOf` refuses every string that starts with a zero byte. That the Python reads integers the
same way is tested, not proved. -/
theorem rlp_natOf_eq_some_iff (b : List UInt8) (k : Nat) :
    Rlp.natOf b = some k ↔ b = Rlp.natBytes k :=
  Checker.Rlp.natOf_eq_some_iff b k

/-- **R5.4** Whatever `Transaction.decodeTx` accepts is, byte for byte, the byte 2 followed by
`Rlp.encode` of the item that `Transaction.itemOfTx` lays out from the 12 fields it returns. -/
theorem decodeTx_canonical (raw : List UInt8) (f : Transaction.TxFields) (a : List UInt8)
    (h : Transaction.decodeTx raw = .ok (f, a)) : raw = 2 :: Rlp.encode (Transaction.itemOfTx f) :=
  Checker.Transaction.decodeTx_eq_encode h

theorem check_accepts_some (raw : List UInt8) (c : Nat) (snd e : List UInt8)
    (t : Transaction.Checked) (h : Transaction.check raw c snd (some e) = .ok t) :
    ∃ f, Transaction.decodeTx raw = .ok (f, snd) ∧
      raw = 2 :: Rlp.encode (Transaction.itemOfTx f) ∧ raw.length ≤ 512 ∧
      f.chainId = c ∧ c ≠ 0 ∧
      snd.length = 20 ∧ f.to = snd ∧
      f.value = 0 ∧ f.accessList = [] ∧
      f.data = e ∧ (∃ cm, parsePayload f.data = .ok cm) ∧
      Transaction.calldataGas f.data ≤ f.gas ∧
      f.maxPriorityFeePerGas ≤ f.maxFeePerGas ∧
      f.v < 2 ∧ 0 < f.r ∧ f.r < Secp256k1.n ∧ 0 < f.s ∧ f.s ≤ Secp256k1.n / 2 ∧
      (∃ qx qy, Secp256k1.recover f.r f.s f.v (Transaction.signingHash f) = some (qx, qy) ∧
        Secp256k1.address qx qy = snd) ∧
      t = { raw := raw, hash := Keccak.keccak256 raw,
            intent := { chainId := c, sender := snd, nonce := f.nonce, gasLimit := f.gas,
                        maxFeePerGas := f.maxFeePerGas,
                        maxPriorityFeePerGas := f.maxPriorityFeePerGas, data := e } } :=
  Checker.Transaction.check_some_ok h

theorem check_accepts_none (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (t : Transaction.Checked) (h : Transaction.check raw c snd none = .ok t) :
    ∃ f, Transaction.decodeTx raw = .ok (f, snd) ∧
      raw = 2 :: Rlp.encode (Transaction.itemOfTx f) ∧ raw.length ≤ 512 ∧
      f.chainId = c ∧ c ≠ 0 ∧
      snd.length = 20 ∧ f.to = snd ∧
      f.value = 0 ∧ f.accessList = [] ∧
      (∃ cm, parsePayload f.data = .ok cm) ∧
      Transaction.calldataGas f.data ≤ f.gas ∧
      f.maxPriorityFeePerGas ≤ f.maxFeePerGas ∧
      f.v < 2 ∧ 0 < f.r ∧ f.r < Secp256k1.n ∧ 0 < f.s ∧ f.s ≤ Secp256k1.n / 2 ∧
      (∃ qx qy, Secp256k1.recover f.r f.s f.v (Transaction.signingHash f) = some (qx, qy) ∧
        Secp256k1.address qx qy = snd) ∧
      t = { raw := raw, hash := Keccak.keccak256 raw,
            intent := { chainId := c, sender := snd, nonce := f.nonce, gasLimit := f.gas,
                        maxFeePerGas := f.maxFeePerGas,
                        maxPriorityFeePerGas := f.maxPriorityFeePerGas, data := f.data } } :=
  Checker.Transaction.check_none_ok h

theorem decodeTx_signed_fields (raw : List UInt8) (f : Transaction.TxFields) (a : List UInt8)
    (h : Transaction.decodeTx raw = .ok (f, a)) :
    ∃ xs : List Rlp.Item, xs.length = 9 ∧
      Transaction.itemOfTx f = .list (xs ++ [.bytes (Rlp.natBytes f.v),
        .bytes (Rlp.natBytes f.r), .bytes (Rlp.natBytes f.s)]) ∧
      raw = 2 :: Rlp.encode (.list (xs ++ [.bytes (Rlp.natBytes f.v),
        .bytes (Rlp.natBytes f.r), .bytes (Rlp.natBytes f.s)])) ∧
      Transaction.signingHash f = natOfBytes (Keccak.keccak256 (2 :: Rlp.encode (.list xs))) :=
  Checker.Transaction.decodeTx_signed_fields h

/-- **R6.3.1** `Transaction.decodeTx raw` refuses with `encoding` exactly when `raw` has fewer
than 2 or more than 512 bytes, or its first byte is 2 and the bytes after it are not
`Rlp.encode` of `Transaction.itemOfTx f` for any `f` with `Transaction.WellShaped f` (`to` has 0
or 20 bytes, every address of the access list 20 bytes and every storage key 32 bytes, `r ≠ 0`
and `s ≠ 0`). -/
theorem decodeTx_refuses_encoding_iff (raw : List UInt8) :
    Transaction.decodeTx raw = .error .encoding ↔
      raw.length < 2 ∨ 512 < raw.length ∨
      (raw.head? = some 2 ∧
        ¬ ∃ f, Transaction.WellShaped f ∧ raw.tail = Rlp.encode (Transaction.itemOfTx f)) :=
  Checker.Transaction.decodeTx_encoding_iff raw

/-- **R6.3.2** `Transaction.decodeTx raw` refuses with `type` exactly when `raw` has 2 to 512
bytes and its first byte is not 2. -/
theorem decodeTx_refuses_type_iff (raw : List UInt8) :
    Transaction.decodeTx raw = .error .type ↔
      2 ≤ raw.length ∧ raw.length ≤ 512 ∧ raw.head? ≠ some 2 :=
  Checker.Transaction.decodeTx_type_iff raw

/-- **R6.3.3** `Transaction.decodeTx raw` refuses with `signature` exactly when `raw` has at most
512 bytes and is the byte 2 followed by `Rlp.encode` of `Transaction.itemOfTx f`, for an `f`
with `Transaction.WellShaped f` such that `2 ≤ v`, or `n / 2 < s`, or `n ≤ r` (with `n` =
`Secp256k1.n` and `v`, `r`, `s` those of `f`), or `Secp256k1.recover` returns `none` for `r`,
`s`, `v` and `Transaction.signingHash f`. `Transaction.signingHash` uses `Keccak.keccak256`,
which is the vendored FIPS 202 specification's Keccak-256 (MK1 of the Mathlib package). -/
theorem decodeTx_refuses_signature_iff (raw : List UInt8) :
    Transaction.decodeTx raw = .error .signature ↔
      raw.length ≤ 512 ∧
        ∃ f, Transaction.WellShaped f ∧ raw = 2 :: Rlp.encode (Transaction.itemOfTx f) ∧
          (2 ≤ f.v ∨ Secp256k1.n / 2 < f.s ∨ Secp256k1.n ≤ f.r ∨
            Secp256k1.recover f.r f.s f.v (Transaction.signingHash f) = none) :=
  Checker.Transaction.decodeTx_signature_iff raw

/-- **R6.3.4** `Transaction.decodeTx raw` accepts with the fields `f` and the address `a` exactly
when `raw` has at most 512 bytes and is the byte 2 followed by `Rlp.encode` of
`Transaction.itemOfTx f`, `Transaction.WellShaped f` holds, `v < 2`, `s ≤ n / 2` and `r < n`
(with `n` = `Secp256k1.n` and `v`, `r`, `s` those of `f`), and `Secp256k1.recover` returns a pair
`(qx, qy)` for `r`, `s`, `v` and `Transaction.signingHash f` with `Secp256k1.address qx qy = a`.
`Transaction.signingHash` and `Secp256k1.address` use `Keccak.keccak256`, which is the vendored
FIPS 202 specification's Keccak-256 (MK1 of the Mathlib package). -/
theorem decodeTx_accepts_iff (raw : List UInt8) (f : Transaction.TxFields) (a : List UInt8) :
    Transaction.decodeTx raw = .ok (f, a) ↔
      raw.length ≤ 512 ∧ Transaction.WellShaped f ∧
      raw = 2 :: Rlp.encode (Transaction.itemOfTx f) ∧
      f.v < 2 ∧ f.s ≤ Secp256k1.n / 2 ∧ f.r < Secp256k1.n ∧
      ∃ qx qy, Secp256k1.recover f.r f.s f.v (Transaction.signingHash f) = some (qx, qy) ∧
        Secp256k1.address qx qy = a :=
  Checker.Transaction.decodeTx_ok_iff raw f a

/-- **R6.4.1** `Transaction.check raw c snd e` refuses with `encoding` exactly when
`Transaction.decodeTx raw` refuses with `encoding`. -/
theorem check_refuses_encoding_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    Transaction.check raw c snd e = .error (.reason .encoding) ↔
      Transaction.decodeTx raw = .error .encoding :=
  Checker.Transaction.check_encoding_iff raw c snd e

/-- **R6.4.2** `Transaction.check raw c snd e` refuses with `type` exactly when
`Transaction.decodeTx raw` refuses with `type`. -/
theorem check_refuses_type_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    Transaction.check raw c snd e = .error (.reason .type) ↔
      Transaction.decodeTx raw = .error .type :=
  Checker.Transaction.check_type_iff raw c snd e

/-- **R6.4.3** `Transaction.check raw c snd e` refuses with `signature` exactly when
`Transaction.decodeTx raw` refuses with `signature`. -/
theorem check_refuses_signature_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    Transaction.check raw c snd e = .error (.reason .signature) ↔
      Transaction.decodeTx raw = .error .signature :=
  Checker.Transaction.check_signature_iff raw c snd e

/-- **R6.4.4** `Transaction.check raw c snd e` refuses with `chain` exactly when
`Transaction.decodeTx raw` accepts with some fields `f` and address `a`, and `f`'s chain id is
not `c`. By R6.3.4, `a` is `Secp256k1.address` of the pair that `Secp256k1.recover` returns for
`Transaction.signingHash f`; `address` and `signingHash` use `Keccak.keccak256`, which is
the vendored FIPS 202 specification's Keccak-256 (MK1 of the Mathlib package). The same holds for
`a` in R6.4.5 to R6.4.13. -/
theorem check_refuses_chain_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    Transaction.check raw c snd e = .error (.reason .chain) ↔
      ∃ f a, Transaction.decodeTx raw = .ok (f, a) ∧ f.chainId ≠ c :=
  Checker.Transaction.check_chain_iff raw c snd e

/-- **R6.4.5** `Transaction.check raw c snd e` refuses with `recipient` exactly when
`Transaction.decodeTx raw` accepts with some fields `f` and address `a`, `f`'s chain id is `c`,
and either `to` is empty, or `a` is `snd` and `to` is not `a`. -/
theorem check_refuses_recipient_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    Transaction.check raw c snd e = .error (.reason .recipient) ↔
      ∃ f a, Transaction.decodeTx raw = .ok (f, a) ∧ f.chainId = c ∧
        (f.to = [] ∨ (a = snd ∧ f.to ≠ a)) :=
  Checker.Transaction.check_recipient_iff raw c snd e

/-- **R6.4.6** `Transaction.check raw c snd e` refuses with `sender` exactly when
`Transaction.decodeTx raw` accepts with some fields `f` and address `a`, `f`'s chain id is `c`,
`to` is not empty, and `a` is not `snd`. Outside the statement, about the Python: ethereum.py
passes `sender` to `to_checksum_address` (line 139), which raises a plain `ValueError`, with no
reason code, when it is given bytes of any length but 20 (eth-utils 6.0.0, eth_utils/address.py,
lines 67-81 and 124-128); `Transaction.check` takes `snd` as bytes, and when the earlier tests
pass, such a `snd` gives `sender`, since `a` is a `Secp256k1.address` (R6.3.4), which has 20
bytes  (Checker/Transaction.lean, lines 273-276). -/
theorem check_refuses_sender_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    Transaction.check raw c snd e = .error (.reason .sender) ↔
      ∃ f a, Transaction.decodeTx raw = .ok (f, a) ∧ f.chainId = c ∧ f.to ≠ [] ∧ a ≠ snd :=
  Checker.Transaction.check_sender_iff raw c snd e

/-- **R6.4.7** `Transaction.check raw c snd e` refuses with `value` exactly when
`Transaction.decodeTx raw` accepts with some fields `f` and address `a`, `f`'s chain id is `c`,
`to` is not empty, `a` is `snd`, `to` is `a`, and the value is not 0. -/
theorem check_refuses_value_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    Transaction.check raw c snd e = .error (.reason .value) ↔
      ∃ f a, Transaction.decodeTx raw = .ok (f, a) ∧ f.chainId = c ∧ f.to ≠ [] ∧ a = snd ∧
        f.to = a ∧ f.value ≠ 0 :=
  Checker.Transaction.check_value_iff raw c snd e

/-- **R6.4.8** `Transaction.check raw c snd e` refuses with `access_list` (`accessList`) exactly
when `Transaction.decodeTx raw` accepts with some fields `f` and address `a`, the conditions of
R6.4.7 before the value hold (`f`'s chain id is `c`, `to` is not empty, `a` is `snd`, `to` is
`a`), the value is 0, and the access list is not empty. -/
theorem check_refuses_accessList_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    Transaction.check raw c snd e = .error (.reason .accessList) ↔
      ∃ f a, Transaction.decodeTx raw = .ok (f, a) ∧ f.chainId = c ∧ f.to ≠ [] ∧ a = snd ∧
        f.to = a ∧ f.value = 0 ∧ f.accessList ≠ [] :=
  Checker.Transaction.check_accessList_iff raw c snd e

/-- **R6.4.9** `Transaction.check raw c snd e` refuses with `payload` exactly when
`Transaction.decodeTx raw` accepts with some fields `f` and address `a`, the conditions of R6.4.8
before the access list hold, the access list is empty, and `parsePayload` refuses the data. -/
theorem check_refuses_payload_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    Transaction.check raw c snd e = .error (.reason .payload) ↔
      ∃ f a, Transaction.decodeTx raw = .ok (f, a) ∧ f.chainId = c ∧ f.to ≠ [] ∧ a = snd ∧
        f.to = a ∧ f.value = 0 ∧ f.accessList = [] ∧ ∃ r, parsePayload f.data = .error r :=
  Checker.Transaction.check_payload_iff raw c snd e

/-- **R6.4.10** `Transaction.check raw c snd e` refuses with `commitment` exactly when
`Transaction.decodeTx raw` accepts with some fields `f` and address `a`, the conditions of R6.4.9
before the payload hold, `parsePayload` accepts the data, and an expected payload `x` is given
(`e = some x`) that is not the data. -/
theorem check_refuses_commitment_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    Transaction.check raw c snd e = .error (.reason .commitment) ↔
      ∃ f a, Transaction.decodeTx raw = .ok (f, a) ∧ f.chainId = c ∧ f.to ≠ [] ∧ a = snd ∧
        f.to = a ∧ f.value = 0 ∧ f.accessList = [] ∧ (∃ cm, parsePayload f.data = .ok cm) ∧
        ∃ x, e = some x ∧ f.data ≠ x :=
  Checker.Transaction.check_commitment_iff raw c snd e

/-- **R6.4.11** `Transaction.check raw c snd e` refuses with `gas` exactly when
`Transaction.decodeTx raw` accepts with some fields `f` and address `a`, the conditions of
R6.4.10 before the commitment hold, the data is `x` whenever `e = some x`, and the gas limit is
below `Transaction.calldataGas` of the data. -/
theorem check_refuses_gas_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    Transaction.check raw c snd e = .error (.reason .gas) ↔
      ∃ f a, Transaction.decodeTx raw = .ok (f, a) ∧ f.chainId = c ∧ f.to ≠ [] ∧ a = snd ∧
        f.to = a ∧ f.value = 0 ∧ f.accessList = [] ∧ (∃ cm, parsePayload f.data = .ok cm) ∧
        (∀ x, e = some x → f.data = x) ∧ f.gas < Transaction.calldataGas f.data :=
  Checker.Transaction.check_gas_iff raw c snd e

/-- **R6.4.12** `Transaction.check raw c snd e` refuses with `fees` exactly when
`Transaction.decodeTx raw` accepts with some fields `f` and address `a`, the conditions of
R6.4.11 before the gas hold, the gas limit is at least `Transaction.calldataGas` of the data, and
the maximum fee is below the priority fee. -/
theorem check_refuses_fees_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    Transaction.check raw c snd e = .error (.reason .fees) ↔
      ∃ f a, Transaction.decodeTx raw = .ok (f, a) ∧ f.chainId = c ∧ f.to ≠ [] ∧ a = snd ∧
        f.to = a ∧ f.value = 0 ∧ f.accessList = [] ∧ (∃ cm, parsePayload f.data = .ok cm) ∧
        (∀ x, e = some x → f.data = x) ∧ Transaction.calldataGas f.data ≤ f.gas ∧
        f.maxFeePerGas < f.maxPriorityFeePerGas :=
  Checker.Transaction.check_fees_iff raw c snd e

/-- **R6.4.13** `Transaction.check raw c snd e` refuses with no reason code
(`TxRefusal.noReason`) exactly when `Transaction.decodeTx raw` accepts with some fields `f` and
address `a`, the conditions of R6.4.12 before the fees hold, the priority fee is at most the
maximum fee, and `f`'s chain id is 0 (so `c` is 0 too). Outside the statement, about the
Python: at this point ethereum.py raises a plain `ValueError`, not `InvalidTransaction`, so it has
no reason code there: `TxIntent` refuses a chain id of 0 (line 61), and `check` builds a
`TxIntent` at line 158 -/
theorem check_refuses_without_reason_iff (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (e : Option (List UInt8)) :
    Transaction.check raw c snd e = .error .noReason ↔
      ∃ f a, Transaction.decodeTx raw = .ok (f, a) ∧ f.chainId = c ∧ f.to ≠ [] ∧ a = snd ∧
        f.to = a ∧ f.value = 0 ∧ f.accessList = [] ∧ (∃ cm, parsePayload f.data = .ok cm) ∧
        (∀ x, e = some x → f.data = x) ∧ Transaction.calldataGas f.data ≤ f.gas ∧
        f.maxPriorityFeePerGas ≤ f.maxFeePerGas ∧ f.chainId = 0 :=
  Checker.Transaction.check_noReason_iff raw c snd e

/-- **R7.1** `Transaction.calldataGas p` is 24,240 for every `p` that `payload` returns. -/
theorem calldataGas_of_payload (c p : List UInt8) (h : payload c = .ok p) :
    Transaction.calldataGas p = 24240 :=
  Checker.Transaction.calldataGas_payload h

/-- **R7.2** `Transaction.calldataGas d` is 21,000, plus 10 for each zero byte of `d`, plus 40 for
each other byte. -/
theorem calldataGas_formula (d : List UInt8) :
    Transaction.calldataGas d = 21000 + 10 * d.count 0 + 40 * (d.length - d.count 0) :=
  Checker.Transaction.calldataGas_eq d

/-- **R11.L** When the evidence is not ready, `outcome` is none of the three confirmed
outcomes. -/
theorem not_confirmed_of_not_evidenceReady (r : VerificationResult) (h : r.evidenceReady = false) :
    outcome r ≠ .pdfConfirmed ∧ outcome r ≠ .digestConfirmed ∧ outcome r ≠ .confirmedNoFile :=
  Checker.not_confirmed_of_not_evidenceReady r h

/-- **E1.1** An input longer than `maxInput` is answered `[1]`. -/
theorem call_too_long (input : ByteArray) (h : maxInput < input.size) :
    (call input).data.toList = [1] :=
  Checker.call_of_long input h

/-- **E1.2** For any other input, the answer of `call` is `dispatch` on the same bytes: the
conversion to and from `ByteArray` changes nothing. -/
theorem call_eq_dispatch (input : ByteArray) (h : input.size ≤ maxInput) :
    (call input).data.toList = dispatch input.data.toList :=
  Checker.call_of_not_long input h

/-- **E1.3** `maxInput` is 65536 bytes. -/
theorem maxInput_eq : maxInput = 65536 :=
  rfl

/-- **E2.1** Parsing the bytes that `frame` writes gives the fields back, when every field is
shorter than 2^32 bytes. -/
theorem unframe_frame (fields : List (List UInt8)) (h : ∀ f ∈ fields, f.length < 2 ^ 32) :
    unframe (frame fields) = some fields :=
  Checker.unframe_frame fields h

/-- **E2.2** Whatever parses is `frame` of what it parses to: no byte may follow the last
field, and a length that runs past the end does not parse. -/
theorem frame_of_unframe (b : List UInt8) (fields : List (List UInt8))
    (h : unframe b = some fields) : b = frame fields :=
  Checker.frame_of_unframe b fields h

/-- **E3.1** Selector 1 is `payload`: status 0 and the payload, or status 2 and the name of the
reason. -/
theorem dispatch_payload (c : List UInt8) (hc : c.length < 2 ^ 32) :
    (∀ p, payload c = .ok p → dispatch (1 :: frame [c]) = 0 :: p) ∧
    (∀ r, payload c = .error r → dispatch (1 :: frame [c]) = 2 :: r.name) :=
  Checker.dispatch_payload c hc

/-- **E3.2** Selector 2 is `parsePayload`: status 0 and the commitment, or status 2 and the
name of the reason. -/
theorem dispatch_parsePayload (data : List UInt8) (hdata : data.length < 2 ^ 32) :
    (∀ c, parsePayload data = .ok c → dispatch (2 :: frame [data]) = 0 :: c) ∧
    (∀ r, parsePayload data = .error r → dispatch (2 :: frame [data]) = 2 :: r.name) :=
  Checker.dispatch_parsePayload data hdata

/-- **E3.3** Selector 3 is `modPow` on three numbers of 32 big-endian bytes each, the modulus
not zero: status 0 and the result as 32 bytes (M2 says the same without naming `modPow`). -/
theorem dispatch_modPow (b e m : List UInt8) (hb : b.length = 32) (he : e.length = 32)
    (hm : m.length = 32) (h0 : natOfBytes m ≠ 0) :
    dispatch (3 :: frame [b, e, m]) =
      0 :: bytesOfNat 32 (modPow (natOfBytes b) (natOfBytes e) (natOfBytes m)) :=
  Checker.dispatch_modPow b e m hb he hm h0

/-- **E3.4** Selector 4 is `commitment`, with the digest first and the opening second: status 0
and the commitment, or status 2 and the name of the reason. -/
theorem dispatch_commitment (d o : List UInt8) (hd : d.length < 2 ^ 32) (ho : o.length < 2 ^ 32) :
    (∀ c, commitment d o = .ok c → dispatch (4 :: frame [d, o]) = 0 :: c) ∧
    (∀ r, commitment d o = .error r → dispatch (4 :: frame [d, o]) = 2 :: r.name) :=
  Checker.dispatch_commitment d o hd ho

/-- **E3.5** Selector 5 is `sha256`: status 0 and the digest. -/
theorem dispatch_sha256 (m : List UInt8) (hm : m.length < 2 ^ 32) :
    dispatch (5 :: frame [m]) = 0 :: sha256 m :=
  Checker.dispatch_sha256 m hm

/-- **E3.6** Selector 6 is `kindMatchesContent` on the name of a kind and three flags: status 0
and one flag. -/
theorem dispatch_kindMatchesContent (k : PackageKind) (t i f : Bool) :
    dispatch (6 :: frame [k.name, flagField t, flagField i, flagField f]) =
      0 :: flagField (kindMatchesContent k t i f) :=
  Checker.dispatch_kindMatchesContent k t i f

/-- **E3.7a** Selector 7 is `outcome`. With no document (the first two fields empty): status 0
and the name of the outcome. -/
theorem dispatch_outcome_noDocument (cm : Bool) (s : ChainStatus) (fin : Finality) (er : Bool) :
    dispatch (7 :: frame [[], [], flagField cm, s.name, fin.name, flagField er]) =
      0 :: (outcome { document := none, commitment := { matched := cm },
                      chain := { status := s, finality := fin }, evidenceReady := er }).name :=
  Checker.dispatch_outcome_noDocument cm s fin er

/-- **E3.7b** Selector 7 with a document (the name of its kind, and whether its digest
matches): status 0 and the name of the outcome. -/
theorem dispatch_outcome_document (k : InputKind) (dm cm : Bool) (s : ChainStatus) (fin : Finality)
    (er : Bool) :
    dispatch (7 :: frame [k.name, flagField dm, flagField cm, s.name, fin.name, flagField er]) =
      0 :: (outcome { document := some { inputKind := k, digestMatches := dm },
                      commitment := { matched := cm }, chain := { status := s, finality := fin },
                      evidenceReady := er }).name :=
  Checker.dispatch_outcome_document k dm cm s fin er

/-- **E3.8** Selector 8 is `Keccak.keccak256`: status 0 and the digest. `Keccak.keccak256` is
the vendored FIPS 202 specification's Keccak-256 (MK1 of the Mathlib package); the answer of the
WebAssembly module is tested, not proved. -/
theorem dispatch_keccak256 (m : List UInt8) (hm : m.length < 2 ^ 32) :
    dispatch (8 :: frame [m]) = 0 :: Keccak.keccak256 m :=
  Checker.dispatch_keccak256 m hm

/-- **E3.9** Selector 9 is `Secp256k1.recover` on `r`, `s` and `z`, three fields of 32 bytes read
as big-endian numbers, and `v`, a field of one byte read as its value: status 0 alone when
`recover` returns nothing; otherwise status 0, then the two returned numbers `qx` and `qy` as 32
bytes each (`bytesOfNat 32`), then `Secp256k1.address qx qy`. Outside the statement, proved beside
it in Checker/EntryLemmas.lean: `qx` and `qy` are below `Secp256k1.p` (`recover_lt_p`), which is
below 256^32, so the 32 bytes of each read back as the number itself (N2). `Secp256k1.address`
uses `Keccak.keccak256`, which is the vendored FIPS 202 specification's Keccak-256 (MK1 of the
Mathlib package). -/
theorem dispatch_recover (r s z : List UInt8) (v : UInt8) (hr : r.length = 32)
    (hs : s.length = 32) (hz : z.length = 32) :
    (Secp256k1.recover (natOfBytes r) (natOfBytes s) v.toNat (natOfBytes z) = none →
      dispatch (9 :: frame [r, s, z, [v]]) = [0]) ∧
    (∀ qx qy, Secp256k1.recover (natOfBytes r) (natOfBytes s) v.toNat (natOfBytes z) =
        some (qx, qy) →
      dispatch (9 :: frame [r, s, z, [v]]) =
        0 :: (bytesOfNat 32 qx ++ bytesOfNat 32 qy ++ Secp256k1.address qx qy)) :=
  Checker.dispatch_recover r s z v hr hs hz

/-- **E3.10** Selector 10 is `Transaction.decodeTx`: when it returns the fields `f` and the
sender `a`, status 0 and, written as `frame` writes fields, `f`'s chain id, nonce, priority fee,
maximum fee and gas limit (each `Rlp.natBytes`, in this order), its recipient `to`, its value
(`Rlp.natBytes`), its data, its access list as `Rlp.encode` of `Transaction.accessListItem`, its
`v`, `r` and `s` (each `Rlp.natBytes`), and `a`; when it refuses, status 2 and the name of the
reason. `Transaction.decodeTx` finds the sender with `Transaction.signingHash` and
`Secp256k1.address`, which use `Keccak.keccak256`: the vendored FIPS 202 specification's Keccak-256
(MK1 of the Mathlib package). -/
theorem dispatch_decode (raw : List UInt8) (hraw : raw.length < 2 ^ 32) :
    (∀ f a, Transaction.decodeTx raw = .ok (f, a) →
      dispatch (10 :: frame [raw]) =
        0 :: frame [Rlp.natBytes f.chainId, Rlp.natBytes f.nonce,
          Rlp.natBytes f.maxPriorityFeePerGas, Rlp.natBytes f.maxFeePerGas, Rlp.natBytes f.gas,
          f.to, Rlp.natBytes f.value, f.data, Rlp.encode (Transaction.accessListItem f.accessList),
          Rlp.natBytes f.v, Rlp.natBytes f.r, Rlp.natBytes f.s, a]) ∧
    (∀ r, Transaction.decodeTx raw = .error r → dispatch (10 :: frame [raw]) = 2 :: r.name) :=
  Checker.dispatch_decode raw hraw

/-- **E3.11a** Selector 11 with an expected payload: for the chain id `c` written as
`Rlp.natBytes c`, a sender `snd` of 20 bytes, the flag 1 and the expected payload `e`, the answer
is what `Transaction.check raw c snd (some e)` returns. When it accepts with `t`: status 0 and,
written as `frame` writes fields, `t`'s hash, then of its intent the chain id (`Rlp.natBytes`),
the sender, the nonce, the gas limit, the maximum fee and the priority fee (each `Rlp.natBytes`,
in this order) and the data. When it refuses with a reason: status 2 and the reason's name. When
it refuses with no reason (`TxRefusal.noReason`): `[1]`. `Transaction.check`'s hash, signing
hash and sender use `Keccak.keccak256` (R6.1), which is the vendored FIPS 202 specification's
Keccak-256 (MK1 of the Mathlib package).
Outside the statement: every field that does not start with a zero byte is `Rlp.natBytes` of a
number (R5.3), and E4 says that no other call of selector 11 gets an answer other than `[1]`. -/
theorem dispatch_check_expected (raw : List UInt8) (c : Nat) (snd e : List UInt8)
    (hraw : raw.length < 2 ^ 32) (hc : (Rlp.natBytes c).length < 2 ^ 32) (hsnd : snd.length = 20)
    (he : e.length < 2 ^ 32) :
    (∀ t, Transaction.check raw c snd (some e) = .ok t →
      dispatch (11 :: frame [raw, Rlp.natBytes c, snd, flagField true, e]) =
        0 :: frame [t.hash, Rlp.natBytes t.intent.chainId, t.intent.sender,
          Rlp.natBytes t.intent.nonce, Rlp.natBytes t.intent.gasLimit,
          Rlp.natBytes t.intent.maxFeePerGas, Rlp.natBytes t.intent.maxPriorityFeePerGas,
          t.intent.data]) ∧
    (∀ r, Transaction.check raw c snd (some e) = .error (.reason r) →
      dispatch (11 :: frame [raw, Rlp.natBytes c, snd, flagField true, e]) = 2 :: r.name) ∧
    (Transaction.check raw c snd (some e) = .error .noReason →
      dispatch (11 :: frame [raw, Rlp.natBytes c, snd, flagField true, e]) = [1]) :=
  Checker.dispatch_check_expected raw c snd e hraw hc hsnd he

/-- **E3.11b** Selector 11 with no expected payload: the same as E3.11a for the flag 0 and an
empty last field, with `Transaction.check raw c snd none` (and the same note on
`Keccak.keccak256`: the vendored FIPS 202 specification's Keccak-256 (MK1 of the Mathlib package)).
(An empty last field with the flag 1
is E3.11a with `e` empty: the Python's `expected_payload=b""`, which is not
`expected_payload=None`.) -/
theorem dispatch_check_noExpected (raw : List UInt8) (c : Nat) (snd : List UInt8)
    (hraw : raw.length < 2 ^ 32) (hc : (Rlp.natBytes c).length < 2 ^ 32)
    (hsnd : snd.length = 20) :
    (∀ t, Transaction.check raw c snd none = .ok t →
      dispatch (11 :: frame [raw, Rlp.natBytes c, snd, flagField false, []]) =
        0 :: frame [t.hash, Rlp.natBytes t.intent.chainId, t.intent.sender,
          Rlp.natBytes t.intent.nonce, Rlp.natBytes t.intent.gasLimit,
          Rlp.natBytes t.intent.maxFeePerGas, Rlp.natBytes t.intent.maxPriorityFeePerGas,
          t.intent.data]) ∧
    (∀ r, Transaction.check raw c snd none = .error (.reason r) →
      dispatch (11 :: frame [raw, Rlp.natBytes c, snd, flagField false, []]) = 2 :: r.name) ∧
    (Transaction.check raw c snd none = .error .noReason →
      dispatch (11 :: frame [raw, Rlp.natBytes c, snd, flagField false, []]) = [1]) :=
  Checker.dispatch_check_noExpected raw c snd hraw hc hsnd

/-- **E3.12** Selector 12 is `Transaction.calldataGas`: status 0 and the gas as 8 bytes
(`bytesOfNat 8`); and the gas is below 2^64. With N2, the 8 bytes read as a big-endian number
are the gas itself. -/
theorem dispatch_calldataGas (data : List UInt8) (hdata : data.length < 2 ^ 32) :
    dispatch (12 :: frame [data]) = 0 :: bytesOfNat 8 (Transaction.calldataGas data) ∧
      Transaction.calldataGas data < 2 ^ 64 :=
  Checker.dispatch_calldataGas data hdata

/-- **E3.13** Selector 13 is `Replay.answer`, for the tests only: a whole run of the command
(`Run.start`, `Run.step`) from a script of the clock, the arguments, the files and curl's output
for each question; status 0 and the ending and the actions, or `[1]` when the fields are no
script. It is not used by the page. -/
theorem dispatch_replay (fields : List (List UInt8)) (h : ∀ f ∈ fields, f.length < 2 ^ 32) :
    dispatch (13 :: frame fields) = Replay.answer fields :=
  Checker.dispatch_replay fields h

/-- **E4** Every other input is answered `[1]`: an answer that is not `[1]` is given only to
one of the calls of E3.1 to E3.12, or to a call of selector 13 whose fields are a script
(`Replay.scriptOf`; the tests' replay of whole runs, `Checker/Replay.lean`). There is no other selector, and no answer other than `[1]`
for a wrong number of fields, a field that is not a flag or a name where one must stand, a field
of selector 3 that is not 32 bytes, a modulus of zero, a field `r`, `s` or `z` of selector 9 that
is not 32 bytes or a field `v` that is not one byte, a chain id of selector 11 that is not
`Rlp.natBytes` of a number, a sender that is not 20 bytes, a flag 0 with a last field that is
not empty, or bytes that are not whole fields. The calls of E3.11a and E3.11b are listed here
too, and one of them may itself be answered `[1]` (E3.11a, E3.11b). -/
theorem wellFormed_of_dispatch_ne (input : List UInt8) (h : dispatch input ≠ [1]) :
    (∃ c, c.length < 2 ^ 32 ∧ input = 1 :: frame [c]) ∨
    (∃ data, data.length < 2 ^ 32 ∧ input = 2 :: frame [data]) ∨
    (∃ b e m, b.length = 32 ∧ e.length = 32 ∧ m.length = 32 ∧ natOfBytes m ≠ 0 ∧
      input = 3 :: frame [b, e, m]) ∨
    (∃ d o, d.length < 2 ^ 32 ∧ o.length < 2 ^ 32 ∧ input = 4 :: frame [d, o]) ∨
    (∃ m, m.length < 2 ^ 32 ∧ input = 5 :: frame [m]) ∨
    (∃ k t i f, input = 6 :: frame [PackageKind.name k, flagField t, flagField i, flagField f]) ∨
    (∃ cm s fin er, input = 7 :: frame [[], [], flagField cm, ChainStatus.name s,
      Finality.name fin, flagField er]) ∨
    (∃ k dm cm s fin er, input = 7 :: frame [InputKind.name k, flagField dm, flagField cm,
      ChainStatus.name s, Finality.name fin, flagField er]) ∨
    (∃ m, m.length < 2 ^ 32 ∧ input = 8 :: frame [m]) ∨
    (∃ r s z v, r.length = 32 ∧ s.length = 32 ∧ z.length = 32 ∧
      input = 9 :: frame [r, s, z, [v]]) ∨
    (∃ raw, raw.length < 2 ^ 32 ∧ input = 10 :: frame [raw]) ∨
    (∃ raw c snd e, raw.length < 2 ^ 32 ∧ (Rlp.natBytes c).length < 2 ^ 32 ∧ snd.length = 20 ∧
      e.length < 2 ^ 32 ∧ input = 11 :: frame [raw, Rlp.natBytes c, snd, flagField true, e]) ∨
    (∃ raw c snd, raw.length < 2 ^ 32 ∧ (Rlp.natBytes c).length < 2 ^ 32 ∧ snd.length = 20 ∧
      input = 11 :: frame [raw, Rlp.natBytes c, snd, flagField false, []]) ∨
    (∃ data, data.length < 2 ^ 32 ∧ input = 12 :: frame [data]) ∨
    (∃ fields, (∀ f ∈ fields, f.length < 2 ^ 32) ∧ (Replay.scriptOf fields).isSome ∧
      input = 13 :: frame fields) :=
  Checker.wellFormed_of_dispatch_ne input h

/-- **E5** Every answer is `[1]`, or 0 and a result, or 2 and the name of a reason of the
Python reference: of an `EvidenceReason` or of a `TxReason`. The result may be empty: selector 9
answers `[0]` when `Secp256k1.recover` returns nothing (E3.9). -/
theorem dispatch_status (input : List UInt8) :
    dispatch input = [1] ∨ (∃ result, dispatch input = 0 :: result) ∨
      (∃ reason : EvidenceReason, dispatch input = 2 :: reason.name) ∨
      (∃ reason : TxReason, dispatch input = 2 :: reason.name) :=
  Checker.dispatch_status input

/-! ## `modPow`, and bytes as numbers -/

/-- **M1** `modPow b e m` is `b ^ e` reduced modulo `m`, for every base, exponent and modulus.
There is no condition on the modulus: for the modulus zero both sides are `b ^ e`, because Lean
defines `n % 0 = n`. (`dispatch` answers `[1]` for a modulus of zero: E4.) -/
theorem modPow_eq (b e m : Nat) : modPow b e m = b ^ e % m :=
  Checker.modPow_eq b e m

/-- **M2** The answer of selector 3 is 32 bytes that, read as a number, are
`base ^ exponent % modulus` itself: nothing is cut off, because the result is below the modulus
and the modulus is below 256^32. This follows from E3.3, M1, N2, N3 and N4, and says what
selector 3 answers without naming `modPow`. -/
theorem dispatch_modPow_value (b e m : List UInt8) (hb : b.length = 32) (he : e.length = 32)
    (hm : m.length = 32) (h0 : natOfBytes m ≠ 0) :
    ∃ r, dispatch (3 :: frame [b, e, m]) = 0 :: r ∧ r.length = 32 ∧
      natOfBytes r = natOfBytes b ^ natOfBytes e % natOfBytes m :=
  Checker.dispatch_modPow_value b e m hb he hm h0

/-- **N1** Bytes are read as a number with the first byte the most significant (big-endian). -/
theorem natOfBytes_cons (x : UInt8) (l : List UInt8) :
    natOfBytes (x :: l) = x.toNat * 256 ^ l.length + natOfBytes l :=
  Checker.natOfBytes_cons x l

/-- **N2** The `len` bytes of a number, read back, are the number reduced to `len` bytes. -/
theorem natOfBytes_bytesOfNat (len n : Nat) : natOfBytes (bytesOfNat len n) = n % 256 ^ len :=
  Checker.natOfBytes_bytesOfNat len n

/-- **N3** `bytesOfNat len n` has `len` bytes. -/
theorem bytesOfNat_length (len n : Nat) : (bytesOfNat len n).length = len :=
  Checker.bytesOfNat_length len n

/-- **N4** A row of bytes read as a number is below 256 to the power of its length: 32 bytes
are a number below 256^32. -/
theorem natOfBytes_lt (l : List UInt8) : natOfBytes l < 256 ^ l.length :=
  Checker.natOfBytes_lt l

/-! ## The bytes of a payload and of a commitment, as the documents state them

`asciiBytes s` is the bytes of the string `s` when every character of it is ASCII. -/

/-- **P1** A payload is the prefix, then two hexadecimal digits for each byte of the
commitment, the high half of the byte first. -/
theorem payload_eq (c p : List UInt8) (h : payload c = .ok p) :
    p = payloadPrefix ++ c.flatMap fun b => [hexDigit (b / 16), hexDigit (b % 16)] :=
  Checker.payload_eq h

/-- **P2** The prefix is the ASCII of `BAIF-TS:blind:v1:`. -/
theorem payloadPrefix_ascii : asciiBytes "BAIF-TS:blind:v1:" = some payloadPrefix :=
  Checker.payloadPrefix_ascii

/-- **P3** The sixteen hexadecimal digits are the ASCII of `0123456789abcdef`: lowercase. -/
theorem hexDigit_ascii :
    asciiBytes "0123456789abcdef" =
      some ((List.range 16).map fun n => hexDigit (UInt8.ofNat n)) :=
  Checker.hexDigit_ascii

/-- **C1** A commitment is `Checker.sha256` of the domain, then the opening, then the digest, as
raw bytes: the opening stands before the digest. That `Checker.sha256` is SHA-256 is tested and
not proved (Checker/Sha256.lean). -/
theorem commitment_eq (d o c : List UInt8) (h : commitment d o = .ok c) :
    c = sha256 (domain ++ o ++ d) :=
  Checker.commitment_eq h

/-- **C2** The preimage of R2.1 is that message: the domain, then the opening, then the digest. -/
theorem preimage_eq (o d : List UInt8) : preimage o d = domain ++ o ++ d :=
  rfl

/-- **C3** The domain is the ASCII of `BAIF-TIMESTAMP/commitment/v1`, then a zero byte. -/
theorem domain_ascii : asciiBytes "BAIF-TIMESTAMP/commitment/v1\x00" = some domain :=
  Checker.domain_ascii

/-- **C4** The domain has 29 bytes. -/
theorem domain_length : domain.length = 29 :=
  Checker.domain_length

/-! ## The names: the bytes of every name that the entry answers or reads

The entry answers with the name of a reason (status 2: E3.1, E3.2, E3.4, E3.10, E3.11a,
E3.11b, E5) and with the name of an outcome (selector 7: E3.7a, E3.7b). It reads the name of a
receipt's kind (selector 6: E3.6), and the names of a document's kind, of a chain status and of
a finality (selector 7: E3.7a, E3.7b). Those requirements write a name as `name`. The seven
below say which bytes each name is: for every value of each of the seven enumerations of
Checker/Types.lean that have names, the ASCII of the string that protocol.py (W1 to W6) or
ethereum.py (W7) writes for it, quoted in the Source. A name with one byte changed makes one of
them false. The kernel evaluates each statement here: none of W1 to W6 rests on the theorems
`name_...` of Checker/TypesLemmas.lean, which say the same one value at a time (TypesLemmas.lean
has no such theorems for `TxReason`). -/

/-- **W1** The names of the two reasons are the ASCII of `encoding` and `payload`: the two
reasons with which protocol.py raises an `EvidenceError`. -/
theorem evidenceReason_names :
    asciiBytes "encoding" = some (EvidenceReason.name .encoding) ∧
    asciiBytes "payload" = some (EvidenceReason.name .payload) := by
  decide +kernel

/-- **W2** The names of the three kinds of a receipt are the ASCII of `evidence`,
`evidence_before_finality` and `pending_record_backup`: the three strings that a receipt's
`package_kind` may hold. -/
theorem packageKind_names :
    asciiBytes "evidence" = some (PackageKind.name .evidence) ∧
    asciiBytes "evidence_before_finality" = some (PackageKind.name .evidenceBeforeFinality) ∧
    asciiBytes "pending_record_backup" = some (PackageKind.name .pendingRecordBackup) := by
  decide +kernel

/-- **W3** The names of the two kinds of a checked document are the ASCII of `pdf` and
`digest`: the values of the Python's `InputKind`. -/
theorem inputKind_names :
    asciiBytes "pdf" = some (InputKind.name .pdf) ∧
    asciiBytes "digest" = some (InputKind.name .digest) := by
  decide +kernel

/-- **W4** The names of the five chain statuses are the ASCII of `valid`, `invalid`, `pending`,
`unavailable` and `not_checked`: the values of the Python's `ChainStatus`. -/
theorem chainStatus_names :
    asciiBytes "valid" = some (ChainStatus.name .valid) ∧
    asciiBytes "invalid" = some (ChainStatus.name .invalid) ∧
    asciiBytes "pending" = some (ChainStatus.name .pending) ∧
    asciiBytes "unavailable" = some (ChainStatus.name .unavailable) ∧
    asciiBytes "not_checked" = some (ChainStatus.name .notChecked) := by
  decide +kernel

/-- **W5** The names of the three finalities are the ASCII of `none`, `included` and
`finalized`: the values of the Python's `Finality`. `noInclusion` is the Python's `NONE`. -/
theorem finality_names :
    asciiBytes "none" = some (Finality.name .noInclusion) ∧
    asciiBytes "included" = some (Finality.name .included) ∧
    asciiBytes "finalized" = some (Finality.name .finalized) := by
  decide +kernel

/-- **W6** The names of the ten outcomes are the ASCII of `pdf_confirmed`, `digest_confirmed`,
`confirmed_no_file`, `match_pending`, `pending`, `processing`, `completing`, `mismatch`,
`invalid` and `unavailable`: the values of the Python's `Outcome`. -/
theorem outcome_names :
    asciiBytes "pdf_confirmed" = some (Outcome.name .pdfConfirmed) ∧
    asciiBytes "digest_confirmed" = some (Outcome.name .digestConfirmed) ∧
    asciiBytes "confirmed_no_file" = some (Outcome.name .confirmedNoFile) ∧
    asciiBytes "match_pending" = some (Outcome.name .matchPending) ∧
    asciiBytes "pending" = some (Outcome.name .pending) ∧
    asciiBytes "processing" = some (Outcome.name .processing) ∧
    asciiBytes "completing" = some (Outcome.name .completing) ∧
    asciiBytes "mismatch" = some (Outcome.name .mismatch) ∧
    asciiBytes "invalid" = some (Outcome.name .invalid) ∧
    asciiBytes "unavailable" = some (Outcome.name .unavailable) := by
  decide +kernel

/-- **W7** The names of the twelve reasons of `TxReason` are the ASCII of `encoding`, `type`,
`signature`, `chain`, `recipient`, `sender`, `value`, `access_list`, `payload`, `commitment`,
`gas` and `fees`: the reasons with which ethereum.py raises an `InvalidTransaction`. Outside the
statement: the docstring of `InvalidTransaction` (ethereum.py, lines 36-37) also lists `nonce`,
which no line of ethereum.py raises, and `TxReason` has no such value. -/
theorem txReason_names :
    asciiBytes "encoding" = some (TxReason.name .encoding) ∧
    asciiBytes "type" = some (TxReason.name .type) ∧
    asciiBytes "signature" = some (TxReason.name .signature) ∧
    asciiBytes "chain" = some (TxReason.name .chain) ∧
    asciiBytes "recipient" = some (TxReason.name .recipient) ∧
    asciiBytes "sender" = some (TxReason.name .sender) ∧
    asciiBytes "value" = some (TxReason.name .value) ∧
    asciiBytes "access_list" = some (TxReason.name .accessList) ∧
    asciiBytes "payload" = some (TxReason.name .payload) ∧
    asciiBytes "commitment" = some (TxReason.name .commitment) ∧
    asciiBytes "gas" = some (TxReason.name .gas) ∧
    asciiBytes "fees" = some (TxReason.name .fees) := by
  decide +kernel

/-- **O1** `mismatch`: exactly when a document was checked and it differs. Nothing else is
read. -/
theorem outcome_eq_mismatch_iff (r : VerificationResult) :
    outcome r = .mismatch ↔ ∃ d, r.document = some d ∧ d.digestMatches = false :=
  Checker.outcome_eq_mismatch_iff r

/-- **O2** `invalid`: exactly when no checked document differs, and the commitment does not
match or the chain status is `invalid`. -/
theorem outcome_eq_invalid_iff (r : VerificationResult) :
    outcome r = .invalid ↔
      (∀ d, r.document = some d → d.digestMatches = true) ∧
      (r.commitment.matched = false ∨ r.chain.status = .invalid) :=
  Checker.outcome_eq_invalid_iff r

/-- **O3** `unavailable`: exactly when no checked document differs, the commitment matches,
and the chain status is `unavailable` or `not_checked`. -/
theorem outcome_eq_unavailable_iff (r : VerificationResult) :
    outcome r = .unavailable ↔
      (∀ d, r.document = some d → d.digestMatches = true) ∧ r.commitment.matched = true ∧
      (r.chain.status = .unavailable ∨ r.chain.status = .notChecked) :=
  Checker.outcome_eq_unavailable_iff r

/-- **O4** `completing`: exactly when no checked document differs, the commitment matches, the
finality is `finalized`, and the chain status is `pending`, or it is `valid` and the evidence is
not ready. -/
theorem outcome_eq_completing_iff (r : VerificationResult) :
    outcome r = .completing ↔
      (∀ d, r.document = some d → d.digestMatches = true) ∧ r.commitment.matched = true ∧
      r.chain.finality = .finalized ∧
      (r.chain.status = .pending ∨ (r.chain.status = .valid ∧ r.evidenceReady = false)) :=
  Checker.outcome_eq_completing_iff r

/-- **O5** `confirmed_no_file`: exactly when no document was checked, the commitment matches,
the chain status is `valid`, the finality is `finalized` and the evidence is ready. -/
theorem outcome_eq_confirmedNoFile_iff (r : VerificationResult) :
    outcome r = .confirmedNoFile ↔
      r.document = none ∧ r.commitment.matched = true ∧ r.chain.status = .valid ∧
      r.chain.finality = .finalized ∧ r.evidenceReady = true :=
  Checker.outcome_eq_confirmedNoFile_iff r

/-- **O6** `pdf_confirmed`: exactly when the checked document is a PDF that matches, the
commitment matches, the chain status is `valid`, the finality is `finalized` and the evidence
is ready. -/
theorem outcome_eq_pdfConfirmed_iff (r : VerificationResult) :
    outcome r = .pdfConfirmed ↔
      r.document = some { inputKind := .pdf, digestMatches := true } ∧
      r.commitment.matched = true ∧ r.chain.status = .valid ∧
      r.chain.finality = .finalized ∧ r.evidenceReady = true :=
  Checker.outcome_eq_pdfConfirmed_iff r

/-- **O7** `digest_confirmed`: exactly when the checked document is a fingerprint that
matches, the commitment matches, the chain status is `valid`, the finality is `finalized` and
the evidence is ready. -/
theorem outcome_eq_digestConfirmed_iff (r : VerificationResult) :
    outcome r = .digestConfirmed ↔
      r.document = some { inputKind := .digest, digestMatches := true } ∧
      r.commitment.matched = true ∧ r.chain.status = .valid ∧
      r.chain.finality = .finalized ∧ r.evidenceReady = true :=
  Checker.outcome_eq_digestConfirmed_iff r

/-- **O8** `match_pending`: exactly when a document was checked and matches, the commitment
matches, the chain status is `valid` or `pending`, and the finality is `included`. -/
theorem outcome_eq_matchPending_iff (r : VerificationResult) :
    outcome r = .matchPending ↔
      (∃ d, r.document = some d ∧ d.digestMatches = true) ∧ r.commitment.matched = true ∧
      (r.chain.status = .valid ∨ r.chain.status = .pending) ∧ r.chain.finality = .included :=
  Checker.outcome_eq_matchPending_iff r

/-- **O9** `pending`: exactly when no document was checked, the commitment matches, the chain
status is `valid` or `pending`, and the finality is `included`. -/
theorem outcome_eq_pending_iff (r : VerificationResult) :
    outcome r = .pending ↔
      r.document = none ∧ r.commitment.matched = true ∧
      (r.chain.status = .valid ∨ r.chain.status = .pending) ∧ r.chain.finality = .included :=
  Checker.outcome_eq_pending_iff r

/-- **O10** `processing`: exactly when no checked document differs, the commitment matches,
the chain status is `valid` or `pending`, and the finality is `none` (no inclusion
established). -/
theorem outcome_eq_processing_iff (r : VerificationResult) :
    outcome r = .processing ↔
      (∀ d, r.document = some d → d.digestMatches = true) ∧ r.commitment.matched = true ∧
      (r.chain.status = .valid ∨ r.chain.status = .pending) ∧ r.chain.finality = .noInclusion :=
  Checker.outcome_eq_processing_iff r

/-! ## `outcome`: sentences that the repository states elsewhere

Each follows from O1 to O10. -/

theorem confirmed_only_when (r : VerificationResult)
    (h : outcome r = .pdfConfirmed ∨ outcome r = .digestConfirmed ∨ outcome r = .confirmedNoFile) :
    r.commitment.matched = true ∧ r.chain.status = .valid ∧ r.chain.finality = .finalized ∧
      r.evidenceReady = true :=
  Checker.confirmed_only_when r h

/-- **O12** `invalid` is given only for a concrete failure: the commitment does not match, or
the chain status is `invalid`. -/
theorem invalid_only_when (r : VerificationResult) (h : outcome r = .invalid) :
    r.commitment.matched = false ∨ r.chain.status = .invalid :=
  Checker.invalid_only_when r h

/-- **O13** When the commitment matches, a chain check that could not be completed is never
presented as a failure of the evidence, nor as a confirmation: if the chain status is
`unavailable` or `not_checked`, the outcome is `unavailable`, or `mismatch` for a checked
document that differs. -/
theorem unavailable_or_mismatch_of_chain_unavailable (r : VerificationResult)
    (hm : r.commitment.matched = true)
    (hs : r.chain.status = .unavailable ∨ r.chain.status = .notChecked) :
    outcome r = .unavailable ∨ outcome r = .mismatch :=
  Checker.unavailable_or_mismatch_of_chain_unavailable r hm hs

/-- **O14** Whenever the outcome is not `mismatch`, a document that was checked matches. This
is what lets the page say "This PDF matches" beside a pending, processing or unavailable result. -/
theorem document_matches_of_not_mismatch (r : VerificationResult) (h : outcome r ≠ .mismatch)
    (d : DocumentResult) (hd : r.document = some d) : d.digestMatches = true :=
  Checker.document_matches_of_not_mismatch r h d hd

/-- **O15** A fingerprint never gives `pdf_confirmed`: the result for a fingerprint does not
claim that a PDF was examined. -/
theorem not_pdfConfirmed_of_fingerprint (r : VerificationResult) (d : DocumentResult)
    (hd : r.document = some d) (hk : d.inputKind = .digest) : outcome r ≠ .pdfConfirmed :=
  Checker.not_pdfConfirmed_of_fingerprint r d hd hk

/-! ## The shape rule, kind by kind

What the Python validator accepts for each kind (protocol.py, lines 135-143). -/

/-- **K1** A receipt of kind `evidence` passes the rule exactly when the transaction, the
inclusion and the finality are all there. -/
theorem kindMatchesContent_evidence_iff (t i f : Bool) :
    kindMatchesContent .evidence t i f = true ↔ (t = true ∧ i = true ∧ f = true) :=
  Checker.kindMatchesContent_evidence_iff t i f

/-- **K2** A receipt of kind `evidence_before_finality` passes the rule exactly when the
transaction and the inclusion are there and the finality is not. -/
theorem kindMatchesContent_evidenceBeforeFinality_iff (t i f : Bool) :
    kindMatchesContent .evidenceBeforeFinality t i f = true ↔ (t = true ∧ i = true ∧ f = false) :=
  Checker.kindMatchesContent_evidenceBeforeFinality_iff t i f

/-- **K3** A receipt of kind `pending_record_backup` passes the rule exactly when at least one
of the transaction, the inclusion and the finality is missing. Which one does not matter. This
is wider than the documents say: they speak of a backup that "may lack the transaction or its
block". -/
theorem kindMatchesContent_pendingRecordBackup_iff (t i f : Bool) :
    kindMatchesContent .pendingRecordBackup t i f = true ↔ (t = false ∨ i = false ∨ f = false) :=
  Checker.kindMatchesContent_pendingRecordBackup_iff t i f

/-- **K4** A receipt that passes the rule and has the transaction and the inclusion and no
finality is `evidence_before_finality` or `pending_record_backup`: the rule does not tell the
two apart. -/
theorem kind_of_transaction_inclusion_no_finality (k : PackageKind)
    (h : kindMatchesContent k true true false = true) :
    k = .evidenceBeforeFinality ∨ k = .pendingRecordBackup :=
  Checker.kind_of_transaction_inclusion_no_finality k h

/-- **KC1** `Keccak.keccak256 m` has 32 bytes, for every message `m`. That `keccak256` is
Keccak-256 is MK1 of the Mathlib package, outside this statement. -/
theorem keccak256_length (m : List UInt8) : (Keccak.keccak256 m).length = 32 :=
  Checker.Keccak.keccak256_length m

/-- **KC2** Every step of `Keccak.absorb`, for every fuel, input and state, is one of two. With
fewer than 136 bytes left it stops and returns the state and the bytes as they are. With 136 or
more, `Keccak.takeLanes 17` reads exactly 17 lanes from them and returns the bytes after the
first 136; the step XORs those 17 lanes into the first 17 lanes of the state, in the order the
statement writes out, applies `Keccak.permute Keccak.roundConstants`, and goes on with the bytes
after the first 136. Outside the statement: what the statement writes out is the body of
`addBlock`'s 17-lane branch; `absorb` calls `addBlock` only in that step, and `keccak256`
reaches `addBlock` only through `absorb`, so `addBlock`'s other branch (any number of lanes but
17) is never reached from either (read from Checker/Keccak.lean). That `keccak256` is
Keccak-256 is MK1 of the Mathlib package, outside this statement. -/
theorem keccak_absorb_succ (fuel : Nat) (m : List UInt8) (s : Keccak.State) :
    (m.length < 136 ∧ Keccak.absorb (fuel + 1) m s = (s, m)) ∨
    (136 ≤ m.length ∧ ∃ l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16,
      Keccak.takeLanes 17 m =
          some ([l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16],
            m.drop 136) ∧
        Keccak.absorb (fuel + 1) m s =
          Keccak.absorb fuel (m.drop 136) (Keccak.permute Keccak.roundConstants
            ⟨s.a00 ^^^ l0, s.a10 ^^^ l1, s.a20 ^^^ l2, s.a30 ^^^ l3, s.a40 ^^^ l4, s.a01 ^^^ l5,
             s.a11 ^^^ l6, s.a21 ^^^ l7, s.a31 ^^^ l8, s.a41 ^^^ l9, s.a02 ^^^ l10, s.a12 ^^^ l11,
             s.a22 ^^^ l12, s.a32 ^^^ l13, s.a42 ^^^ l14, s.a03 ^^^ l15, s.a13 ^^^ l16, s.a23,
             s.a33, s.a43, s.a04, s.a14, s.a24, s.a34, s.a44⟩)) :=
  Checker.Keccak.absorb_succ fuel m s

theorem range_of_recover (r s v z : Nat) (q : Nat × Nat) (h : Secp256k1.recover r s v z = some q) :
    0 < r ∧ r < Secp256k1.n ∧ 0 < s ∧ s < Secp256k1.n ∧ v < 2 :=
  Checker.Secp256k1.range_of_recover h

theorem address_eq_drop_keccak256 (qx qy : Nat) :
    Secp256k1.address qx qy = (Keccak.keccak256 (bytesOfNat 32 qx ++ bytesOfNat 32 qy)).drop 12 ∧
      (Secp256k1.address qx qy).length = 20 :=
  ⟨Checker.Secp256k1.address_eq_drop qx qy, Checker.Secp256k1.address_length qx qy⟩

end Checker.Requirements
