import External.rhine.rhine_model.SignatureChecks

namespace RHINE_Protocol_NSDI23_Revision.Normal_Resolution_Child_T2_Update
open Tamarin.Semantics GroundExecution SignatureChecks

theorem refutation : ¬ RHINE_Protocol_NSDI23_Revision.Normal_Resolution_Child_T2_Update := by
  rintro ⟨tr,adm,holds⟩
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  obtain ⟨p,_,c,_,old,_,ca,_,l1,_,l2,_,key,_,ca',_,l1',_,l2',_,u,_,qid,_,name,_,i1,i2,i3,i4,j1,j2,_,_,_,updated,_,_,accepted,_⟩ := holds θ b.sorted
  obtain ⟨n,fresh⟩ := updateKey adm.1 updated
  obtain ⟨k,publicKey⟩ := acceptanceKey adm accepted
  cases fresh.symm.trans publicKey

#tamarin_check_axioms refutation
end RHINE_Protocol_NSDI23_Revision.Normal_Resolution_Child_T2_Update
