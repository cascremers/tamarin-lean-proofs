import Distribution.examples.fm24_cardpayments.Shared.Issuer.CardIssuerCommitOrigin
import TamarinDyLean.ProtocolProofs.LinearStages

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private noncomputable abbrev ticket (t : C) := pair (first t) (pair (txAtc t) (cls (lit "Issuer")))
private def sameTransaction (t : C) (args : List C) := args[2]? = some t

private theorem ticketOf (p d v x n a h id : M) :
    ticket (cls (txn p d v x n a h id)) = cls (tuple p (tuple n (lit "Issuer"))) := by
  simp only [ticket,txAtc,txnClass,transaction,tuple,binClass,firstPair,restPair]

private theorem marked {ex : Exe} (valid : Valid ex) (t : C) {ep} (producer : ep ∈ deep.producers "Issuer_Checked_AC")
    {i σ} (fire : Fire ex i ep.1 σ) (same : sameTransaction t (ep.2.inst E σ).args) :
    ∃ a : M, a.Built deep.sig ∧ cls a = ticket t ∧ ex.trace.actionOccursAt (row "Once" [ticket t]) (tick i) := by
  change ep ∈ [(R[33],R[33].conclusions[0]),(R[34],R[34].conclusions[0])] at producer
  simp only [List.mem_cons,List.not_mem_nil,or_false] at producer
  rcases producer with rfl | rfl
  all_goals obtain rfl := Option.some.inj same
  · have ticketEq : ticket (cls (R[33].conclusions[0].args[2].inst σ)) =
        cls (tuple (F σ "PAN") (tuple (V σ "ATC") (lit "Issuer"))) := ticketOf ..
    refine ⟨_,deep.built_term (by intro h; contradiction) fire.sorted R[33].actions[0].args[0] (by decide +kernel),ticketEq.symm,?_⟩
    exact ticketEq.symm ▸ (show ex.trace.actionOccursAt (row "Once" [cls (tuple (F σ "PAN") (tuple (V σ "ATC") (lit "Issuer")))]) (tick i) from
      (fire.firingAt valid).action R[33].actions[0] (by decide +kernel))
  · have ticketEq : ticket (cls (R[34].conclusions[0].args[2].inst σ)) =
        cls (tuple (F σ "PAN") (tuple (V σ "ATC") (lit "Issuer"))) := ticketOf ..
    refine ⟨_,deep.built_term (by intro h; contradiction) fire.sorted R[34].actions[0].args[0] (by decide +kernel),ticketEq.symm,?_⟩
    exact ticketEq.symm ▸ (show ex.trace.actionOccursAt (row "Once" [cls (tuple (F σ "PAN") (tuple (V σ "ATC") (lit "Issuer")))]) (tick i) from
      (fire.firingAt valid).action R[34].actions[0] (by decide +kernel))

theorem oneIssuerCommit {ex : Exe} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig) (t : C) :
    LinearStages.Single ex "Issuer_Commits" (sameTransaction t) := by
  have one : LinearStages.Single ex "Issuer_Checked_AC" (sameTransaction t) := by
    apply LinearStages.fromUniqueOutput valid _ _ (by decide +kernel)
    intro p hp q hq i j σ τ left right x y
    obtain ⟨a,built,ha,am⟩ := marked valid t hp left x
    obtain ⟨_,_,_,bm⟩ := marked valid t hq right y
    rw [← ha] at am bm
    have time : tick i = tick j := adm.2 deep.restrictions[2] (List.getElem_mem ..) θ sorts a built
      (tick i) (tick j) ⟨am,bm⟩
    have same : i + 1 = j + 1 := by exact_mod_cast time
    omega
  apply LinearStages.transfer valid one
  intro ep member i σ _ key
  change ep ∈ [(R[37],R[37].conclusions[0]),(R[38],R[38].conclusions[0])] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact ⟨by decide +kernel,R[37].premises[0],.head _,rfl,rfl,key⟩
  · exact ⟨by decide +kernel,R[38].premises[0],.head _,rfl,rfl,key⟩

theorem commitTime {ex u v bank peer bank' peer' role t} (valid : Valid ex) (adm : deep.IsAdmissibleTrace ex.trace)
    (θ : Valuation FV PV) (sorts : θ.RespectsSorts deep.sig)
    (left : ex.trace.actionOccursAt (row "Commit" [cls bank,cls peer,cls (body role t)]) u)
    (right : ex.trace.actionOccursAt (row "Commit" [cls bank',cls peer',cls (body role t)]) v) : u = v := by
  obtain ⟨i,σ,f,rfl,_,a,_⟩ := commitOrigin valid left
  obtain ⟨j,τ,g,rfl,_,b,_⟩ := commitOrigin valid right
  exact congrArg tick (LinearStages.unique (oneIssuerCommit valid adm θ sorts (cls t)) f g
    (p := R[39].premises[0]) (q := R[39].premises[0]) (.head _) (.head _) rfl rfl rfl rfl
    (congrArg some a.symm) (congrArg some b.symm))

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
