import External.lb_rcppa.lbrcppa02.Registration

namespace LB_RCPPA.P1_ppid_uniqueness
open Tamarin.Semantics GroundExecution Flow Registration

theorem proof : LB_RCPPA.P1_ppid_uniqueness := by
  intro tr adm θ _ v1 _ v2 _ p _ i j ⟨one,two⟩
  change tr.actionOccursAt (row "SetupSignatureKey" [cls v1,cls p]) i at one
  change tr.actionOccursAt (row "SetupSignatureKey" [cls v2,cls p]) j at two
  obtain ⟨a,k,v,av,ap⟩ := initialIdentifier adm.1 one
  obtain ⟨b,k',v',bv,bp⟩ := initialIdentifier adm.1 two
  have same := av.symm.trans ((identifierFields (ap.trans bp.symm)).2.trans bv)
  refine ⟨Msg.cls_eq_iff.mp same,?_⟩
  let flow : PrefixBudget.Flow := ⟨["Vehicle_Wait"],"SetupSignatureKey",1,⟨"vid",.fresh⟩⟩
  exact flow.uniqueTime (T := T) (f := row "SetupSignatureKey" [cls v1,cls p]) (h := row "SetupSignatureKey" [cls v2,cls p]) (by decide +kernel) (by decide +kernel) tags.literals adm.1
    (cls v2) [] rfl rfl (congrArg (fun z => [z]) same) rfl one two

#tamarin_check_axioms proof
end LB_RCPPA.P1_ppid_uniqueness
