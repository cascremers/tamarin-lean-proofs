import External.rhine.rhine_model.ChildKeys

namespace RHINE_Protocol_NSDI23_Revision.Attack_Update_1
open Tamarin.Semantics GroundExecution SignatureChecks

theorem refutation : ¬ RHINE_Protocol_NSDI23_Revision.Attack_Update_1 := by
  rintro ⟨tr,adm,holds⟩
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  obtain ⟨p,_,c,hc,old,ho,ca,_,l1,_,l2,_,newKey,_,ca',_,l1',_,l2',_,actual,ha,
    i,j,u,v,w,delegated,updated,different,_⟩ := holds θ b.sorted
  exact different (Msg.cls_eq_iff.mp (ChildKeys.originalKey adm hc ho ha delegated updated))

#tamarin_check_axioms refutation
end RHINE_Protocol_NSDI23_Revision.Attack_Update_1
