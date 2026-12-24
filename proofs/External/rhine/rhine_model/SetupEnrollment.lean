import External.rhine.rhine_model.SetupMessages

namespace RHINE_Protocol_NSDI23_Revision.SetupEnrollment
open Tamarin.Semantics GroundExecution SignatureChecks SetupMessages
open ParentRegistration (pub fr pk)

private def arg (f : GFact FV PV E) (i : Nat) := f.args[i]?

/-- A child submitting its SDReq uses its own public zone key and a registered
parent. Both choices survive the two local transitions through acceptance. -/
theorem enrolled {tr : Trace FV PV E} {t σ} (child : FiringAt T tr t R[21] σ) :
    (∃ w ρ, FiringAt T tr w R[4] ρ ∧ cls (pub ρ "P") = cls (pub σ "P")) ∧
    cls (msg σ "zpkC") = cls (pk (fr σ "zskC")) := by
  obtain ⟨ep,mem,τ,v,_,request,state⟩ := child.origin R[21].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[12],R[12].conclusions[0])] at mem
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨ep,mem,π,w,_,submit,earlier⟩ := request.origin R[12].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[10],R[10].conclusions[0])] at mem
  obtain rfl := List.mem_singleton.mp mem
  have signed := (Option.some.inj (congrArg (fun f => arg f 3) earlier)).trans
    (Option.some.inj (congrArg (fun f => arg f 2) state))
  have keys : cls (fr π "zskC") = cls (fr σ "zskC") :=
    (Option.some.inj (congrArg (fun f => arg f 1) earlier)).trans
      (Option.some.inj (congrArg (fun f => arg f 1) state))
  have fields := (parts (parts (parts (parts (parts signed).1).2).2).2).2
  obtain ⟨publicKey,rest⟩ := parts fields
  have parent : cls (pub π "P") = cls (pub σ "P") := (parts rest).1
  obtain ⟨u,ρ,init,who,_⟩ := ParentRegistration.lookup submit R[10].premises[1] (List.getElem_mem ..) rfl
    (show (R[10].premises[1].inst E π).args = [cls (pub π "P"),cls (msg π "zpkP")] from rfl)
  refine ⟨⟨u,ρ,init,who.trans parent⟩,publicKey.symm.trans ?_⟩
  exact Msg.cls_eq_iff.mpr (EqE.cong "pk" [] [] (Msg.cls_eq_iff.mp keys))

end RHINE_Protocol_NSDI23_Revision.SetupEnrollment
