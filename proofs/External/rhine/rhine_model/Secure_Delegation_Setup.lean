import External.rhine.rhine_model.SetupApproval
import External.rhine.rhine_model.SetupEnrollment

namespace RHINE_Protocol_NSDI23_Revision.Secure_Delegation_Setup
open Tamarin.Semantics GroundExecution SignatureChecks SetupMessages SetupApproval
open ParentRegistration (pub fr pk)

theorem proof : RHINE_Protocol_NSDI23_Revision.Secure_Delegation_Setup := by
  intro tr adm θ _ p _ c _ key _ ca _ l1 _ l2 _ i j hypothesis
  obtain ⟨_,delegated,_,parentClean,logClean⟩ := hypothesis
  obtain ⟨ep,member,σ,accept,event⟩ := T.firing_of_action adm.1 delegated
  change ep ∈ [(R[21],R[21].actions[6])] at member
  obtain rfl := List.mem_singleton.mp member
  have fields := congrArg (fun f : GFact FV PV E => f.args) event
  change [cls (msg σ "epoch"),cls (msg σ "zone"),cls (pub σ "P"),cls (pub σ "C"),cls (fr σ "zskC"),
    cls (pub σ "CA"),cls (pub σ "L1"),cls (pub σ "L2")] =
    [cls (.app "epoch" [lit "T0"]),cls (.app "zone" [lit "ChildX"]),cls p,cls c,cls key,cls ca,cls l1,cls l2] at fields
  simp only [List.cons.injEq,and_true] at fields
  obtain ⟨epoch,zone,parent,child,childKey,issuer,first,second⟩ := fields
  have witness : ∃ t τ, t < j ∧ FiringAt T tr t R[17] τ ∧ parameters τ = parameters σ := by
    rcases logClean with left | right
    · apply logged adm accept false
      intro s earlier seen
      change tr.actionOccursAt (row "Compromised" [cls (pub σ "L1")]) s at seen
      rw [first] at seen
      exact left ⟨s,seen,earlier⟩
    · apply logged adm accept true
      intro s earlier seen
      change tr.actionOccursAt (row "Compromised" [cls (pub σ "L2")]) s at seen
      rw [second] at seen
      exact right ⟨s,seen,earlier⟩
  obtain ⟨t,τ,lt,logger,params⟩ := witness
  obtain ⟨⟨w,ρ,init,who⟩,ownKey⟩ := SetupEnrollment.enrolled accept
  obtain ⟨v,π,other,lookup,_⟩ := ParentRegistration.lookup logger R[17].premises[4] (List.getElem_mem ..) rfl
    (show (R[17].premises[4].inst E τ).args = [cls (pub τ "P"),cls (msg τ "zpkP")] from rfl)
  have loggerParent := lookup.symm.trans ((ParentRegistration.same adm other init).trans (who.trans parent))
  obtain ⟨u,approved,before⟩ := parentApproved adm logger (fun s earlier seen => by
    rw [loggerParent] at seen
    exact parentClean ⟨s,seen,Std.lt_trans earlier lt⟩)
  rw [params,loggerParent] at approved
  have certified : cls (msg σ "zpkC") = cls (pk key) :=
    ownKey.trans (Msg.cls_eq_iff.mpr (EqE.cong "pk" [] [] (Msg.cls_eq_iff.mp childKey)))
  refine ⟨u,?_,Std.lt_trans before lt⟩
  change tr.actionOccursAt (row "SDApproved" [cls (.app "epoch" [lit "T0"]),cls (.app "zone" [lit "ChildX"]),
    cls p,cls c,cls (pk key),cls ca,cls l1,cls l2]) u
  simpa only [Parameters.approved,parameters,epoch,zone,child,certified,issuer,first,second] using approved

#tamarin_check_axioms proof
end RHINE_Protocol_NSDI23_Revision.Secure_Delegation_Setup
