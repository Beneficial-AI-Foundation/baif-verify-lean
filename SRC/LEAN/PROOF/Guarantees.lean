module

public import SPEC.Checker.Guarantees
public import PROOF.Checker.CommandFacts

public section

set_option autoImplicit false

namespace Checker.Guarantees

open Checker.ChainRequirements Checker.ChainRequirements.Spec
open Checker.CommandFacts Checker.ProviderView

theorem confirmation : Specifications.confirmation := by
  intro i es e r hr
  refine ⟨success e r, fun _ ha => (A7_run ha hr).1, fun hc => ?_⟩
  obtain ⟨hm,hv,hf,ha,ho⟩ := (X42_confirmation e r).mp ((success e r).mp hc)
  obtain ⟨_,_,_,_,_,_,_,h⟩ := run_result_of hr
  obtain ⟨_,_,_,_,_,_,_,_,_,ht,_⟩ := R8 h hv
  exact ⟨hm,hv,hf,⟨_,ht⟩,ha,((X4 h).mp ha).imp_right And.left,ho⟩

theorem plannedSuccess : Specifications.plannedSuccess := by
  intro e r
  unfold plannedCode
  rw [X7_result]
  cases outcome r.toResult <;> simp [Confirmed, exitOf]

theorem reportDelivered : Specifications.reportDelivered := by
  intro i a evs acts j doc sj e st ans r qs w hargs hf hev hst hurl hv
  exact (run_render hargs hf hev hst hurl hv).1

theorem evidenceBytes : Specifications.evidenceBytes := by
  intro i es
  refine ⟨?_, fun pre pdf joined tail => A7_empty pre pdf joined tail i.now es⟩
  intro e r hr
  obtain ⟨a,b,v,_,ha,hb,ht,he,_⟩ := inputsOfResult hr
  exact ⟨a,b,v,ha,hb,ht,he,A7_nonempty ha⟩

theorem pdfMismatch : Specifications.pdfMismatch := by
  intro i a es e r p ha hp hr
  obtain ⟨_,_,_,doc,ha',_,_,_,hc,hp'⟩ := inputsOfResult hr
  cases ha.symm.trans ha'
  refine ⟨fun he => (A7_nonempty ha).1 (he ▸ hp), ?_⟩
  obtain ⟨dg,ht,rfl⟩ := hp' p hp
  obtain ⟨_,_,_,_,hv,_⟩ := hc
  have hd := (fields hv).1
  have iffDiff : outcome r.toResult = .mismatch ↔ dg ≠ e.documentSha256 := by
    rw [outcome_eq_mismatch_iff]
    simp [Report.toResult, hd]
  refine ⟨dg,ht,iffDiff,fun h => ?_⟩
  rw [X7_result, (X8_result e r).1, iffDiff.mpr h, X8_text]
  exact ⟨rfl,rfl⟩

theorem digestMismatch : Specifications.digestMismatch := by
  intro i es e r a t ha hn ht hr
  exact digestOfReport ha hn ht hr

theorem confirmedTransaction : Specifications.confirmedTransaction := by
  intro i es e r hr hc
  obtain ⟨_,_,_,_,_,_,_,h⟩ := run_result_of hr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hth,_,_,t,cid,addr,pl,raw,ck,ht,hm,hcid,hc',ha,hpl,hck,hhash,_⟩ :=
    R8 h (validOfConfirmation (e := e) hc)
  obtain ⟨f,hd,hraw,_,hchain,_,_,hto,hval,_,hdata,_,_,_,_,_,_,_,_,_,rfl⟩ :=
    Transaction.check_some_ok hck
  rw [← hhash] at hth
  exact ⟨commitmentValue hm,t,cid,addr,raw,f,ht,ha,hcid,hc',hth,hd,hraw,hchain,hto,hval,hdata.symm ▸ hpl⟩

theorem finalEvidence : Specifications.finalEvidence := by
  intro i es e r hr hk hv
  obtain ⟨_,_,_,_,_,_,_,h⟩ := run_result_of hr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hth,hn,hbh,t,_,_,_,_,_,ht,_,_,_,_,_,_,_,hf⟩ := R8 h hv
  obtain ⟨inc,hi,hnum,hhash,_,htx⟩ := hf (by simp [hk])
  obtain ⟨_,ts,hi',hts,hdate⟩ := X3_valid h hk hv
  cases hi.symm.trans hi'
  exact ⟨t,inc,_,ts,ht,hi,htx ▸ hth,hnum,hn,hhash.symm ▸ hbh,hts,hdate⟩

theorem signerHistory : Specifications.signerHistory := by
  intro i a es e r p ha hp hr hv
  obtain ⟨hne,b,j,t,starts,us,ts,hm,hs,_,ht,hst,hrest⟩ := A4_run ha hp hr hv
  obtain ⟨_,_,_,v,htext,hj⟩ := scanJson_slice hs
  rw [signers_spec hj] at hst
  exact ⟨hne,b,v,t,starts,us,ts,hm,htext,ht,hst,hrest⟩

theorem recordedTime : Specifications.recordedTime := by
  intro i es e r ts hr ht
  obtain ⟨_,_,_,_,_,_,_,_,⟨_,_,_,_,h,hxs⟩,_⟩ := inputsOfResult hr
  have hv := (fields h).2.1 ts ht
  rcases hxs with ⟨rfl,rfl⟩ | ⟨_,hu⟩
  · obtain ⟨p,th,n,bh,idx,blk,hlen,hf,hfin,ht',hp,hth,hn,hbh,_⟩ := R8 h hv
    rw [List.length_map] at hlen
    exact ⟨hv,hfin,hp,p,th,n,bh,idx,blk,hlen,hf,Option.some.inj (ht.symm.trans ht'),hth,hn,hbh⟩
  · cases hv.symm.trans hu

theorem providerFailure : Specifications.providerFailure := by
  intro i es e r hr
  intro xs unavailable
  obtain ⟨_,_,_,_,_,_,_,_,⟨_,_,_,_,h,hxs⟩,_⟩ := inputsOfResult hr
  rcases hxs with ⟨rfl,rfl⟩ | ⟨hempty,_⟩
  · have result {k : Nat} {q a} (hx : xs[k]? = some (q,a))
        (hu : r.chain.status = .unavailable) : unavailable := by
      have neq : xs.map Prod.fst ≠ [] := by
        intro he
        have : xs = [] := List.map_eq_nil_iff.mp he
        simp [this] at hx
      have hm := (fields h).2.2 neq
      refine ⟨hu,?_,?_⟩
      · cases ht : r.chain.recordedTime with
        | none => rfl
        | some ts => cases hu.symm.trans ((fields h).2.1 ts ht)
      · rw [X7_result]
        rcases unavailable_or_mismatch_of_chain_unavailable r.toResult hm (.inl hu) with ho | ho
        · exact .inl ⟨ho, by rw [ho]; rfl⟩
        · exact .inr ⟨ho, by rw [ho]; rfl⟩
    have pair {k : Nat} {q a} (hx : xs[k]? = some (q,a)) :
        (xs.map Prod.fst)[k]? = some q ∧ (xs.map Prod.snd)[k]? = some a := by
      simp only [List.getElem?_map, hx, Option.map_some, and_self]
    refine ⟨?_,?_,?_,?_⟩
    · intro k tag full d hx hn
      obtain ⟨hu,hw⟩ := missingBlock h (pair hx).1 (pair hx).2 hn
      exact ⟨result hx hu,hw⟩
    · intro j th d hb hx hn
      obtain ⟨hu,hw⟩ := R9d h (pair hx).1 hb (pair hx).2 hn
      exact ⟨result hx hu,hw⟩
    · intro k q d hx hm
      have hq := (pair hx).1
      obtain ⟨hlen,_,_,he,hu,_⟩ := R9b (k := k) (by rw [h]; exact hq) (pair hx).2 hm
      rw [h] at he hlen
      cases he
      exact ⟨result hx hu, by simpa only [SubRun.questions,List.length_map] using hlen⟩
    · intro k seen q reply hx bad
      have hb := (pair hx).2
      have hk := (List.getElem?_eq_some_iff.mp (pair hx).1).choose
      have fails : (checkedAnswer seen q reply).2 = .unreachable ∨
          (checkedAnswer seen q reply).2 = .rpcError := by
        rcases bad with rfl | rfl | ⟨d,rfl,hbad⟩
        · exact .inl rfl
        · exact .inr rfl
        left
        rw [(A1_history seen q d).2]
        · rintro ⟨right,ok⟩
          rcases hbad with hw | ⟨x,old,hx',ho,hbad⟩
          · exact right hw
          obtain ⟨⟨hc,hi⟩,ho'⟩ := ok x hx' old ho
          exact hbad.elim (· hc) (fun m => m.elim (· hi) (· ho'))
      obtain ⟨hlen,_,_,he,hu,hw⟩ := R9a (k := k) (by rw [h]; exact hk)
        (by rcases fails with hf|hf
            · exact .inl (hb.trans (congrArg some hf))
            · exact .inr (hb.trans (congrArg some hf)))
      rw [h] at he hlen
      cases he
      exact ⟨result hx hu,hw,by simpa only [SubRun.questions,List.length_map] using hlen⟩
  · simp [xs,hempty]

end Checker.Guarantees
