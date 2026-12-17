module

public import PROOF.Checker.TransactionLemmas
public import PROOF.Checker.LocateContract
public import PROOF.Checker.ReportContract
public import CODE.Checker.Replay

public section

namespace Checker.Transaction

/-- The item that `Listed.signed` encodes (`itemOfTx`) has its lists nested at most 4 deep (the
fields, the access list, an entry, its keys): the bound of the third call site of `Rlp.encode`. -/
theorem itemOfTx_depth (f : TxFields) : (itemOfTx f).depth ≤ 4 := by
  have hkeys (ks : List (List UInt8)) : Rlp.Item.depthList (ks.map Rlp.Item.bytes) = 0 := by
    induction ks with
    | nil => simp [Rlp.Item.depthList]
    | cons k ks ih => simp [Rlp.Item.depthList, Rlp.depth_bytes, ih]
  have hal : (accessListItem f.accessList).depth ≤ 3 := by
    rw [accessListItem_eq, Rlp.depth_list]
    have : Rlp.Item.depthList (f.accessList.map (fun e =>
        Rlp.Item.list [.bytes e.address, .list (e.storageKeys.map Rlp.Item.bytes)])) ≤ 2 := by
      rw [Rlp.depthList_le_iff]
      intro i hi
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hi
      simp [Rlp.depth_list, Rlp.depth_bytes, Rlp.Item.depthList, hkeys]
    omega
  simp only [itemOfTx, Rlp.depth_list, Rlp.Item.depthList, Rlp.depth_bytes]
  omega

end Checker.Transaction

end
