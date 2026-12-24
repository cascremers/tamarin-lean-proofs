import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_fairnessB.Theory
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.GjmResponderFairnessEvidence

namespace GJMLocks
open Tamarin.Semantics Response Fairness Fairness.Responder
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- Acceptance by the judge entails completion of a responder session with
the same contract, unless that responder has been corrupted. -/
theorem fullfairnessB_proof : fullfairnessB := by
  apply fullfairnessB.semantics_iff.1
  intro tr adm θ sorted time a _ b _ ct _ judged
  obtain ⟨ex,ok,rfl⟩ := adm.1
  let H : Run := ⟨ex,ok,adm,θ,sorted⟩
  obtain ⟨ep,found,σ,i,f,_,eq⟩ := Execution.fired_of_action (T := deep) ok judged
  change ep ∈ [(R[106],R[106].actions[2])] at found
  obtain rfl := List.mem_singleton.mp found
  obtain ⟨_,τ,read,ps⟩ := origin106at105 (H := H) f
  let p := parties σ
  have ea : Q (.pub p.a) = Q a :=
    (congrArg Q (pubForm f.sorted "A")).symm.trans (congrArg (fun g => g.args.getD 0 (Q (lit "missing"))) eq)
  have eb : Q (.pub p.b) = Q b :=
    (congrArg Q (pubForm f.sorted "B")).symm.trans (congrArg (fun g => g.args.getD 1 (Q (lit "missing"))) eq)
  have scope : contract σ = norm ct := congrArg (col 2) eq
  have et : Q (terms p) = Q ct := (congrArg Q ((contractOf f.sorted).symm.trans scope)).trans (classNorm _)
  by_cases corrupt : CorruptedB H p
  · obtain ⟨t,act⟩ := corrupt
    apply Or.inr
    refine ⟨t,?_⟩
    change Act H.ex "Corrupt" [b] t
    simpa only [Act,List.map_cons,List.map_nil,eb] using act
  · have ps' : parties τ = p := ps
    have done : FinishedB H p := ps' ▸ judgeFinishB (H := H) read (ps' ▸ corrupt)
    obtain ⟨sid,bs,t,act⟩ := done
    apply Or.inl
    refine ⟨t,sid,bs,?_⟩
    change Act H.ex "ContractB" [a,b,ct,sid] t
    simpa only [Act,args,List.map_cons,List.map_nil,ea,eb,et] using act

end GJMLocks
