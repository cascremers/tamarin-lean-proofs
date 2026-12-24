import External.rhine.rhine_model.UpdateConfirmation

namespace RHINE_Protocol_NSDI23_Revision.Delegation_Setup_Update
open Tamarin.Semantics GroundExecution SignatureChecks

theorem refutation : ¬ RHINE_Protocol_NSDI23_Revision.Delegation_Setup_Update := by
  rintro ⟨tr,adm,holds⟩
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  obtain ⟨p,_,c,_,old,_,ca,_,l1,_,l2,_,key,_,ca',_,l1',_,l2',_,i1,i2,i3,i4,_,_,_,updated,_,clean⟩ := holds θ b.sorted
  obtain ⟨ep,he,σ,fire,_⟩ := T.firing_of_action adm.1 updated
  change ep ∈ [(R[32],R[32].actions[6])] at he
  obtain rfl := List.mem_singleton.mp he
  exact UpdateConfirmation.noAcceptance adm (fun a ha t event => clean ⟨a,ha,t,event⟩) fire

#tamarin_check_axioms refutation
end RHINE_Protocol_NSDI23_Revision.Delegation_Setup_Update
