import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.ServiceResource

open SAML_signed_norelaystate_weakid

namespace SAML_signed_norelaystate_weakid_ClientSP.sec_SP_Client_Resource_Secrecy
open Tamarin.Semantics GroundExecution Envelope TLS Identity

theorem proof : SAML_signed_norelaystate_weakid_ClientSP.sec_SP_Client_Resource_Secrecy := by
  intro tr adm θ _ sp _ idp built url _ res _ cid _ ts _ ida _ i seen
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[20],R[20].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have data := congrArg (fun f : GFact FV PV E => f.args) eq
  change [cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩),cls (σ ⟨"clientID",.fresh⟩),cls (pair (σ ⟨"res",.fresh⟩) (pair (σ ⟨"url",.pub⟩) (σ ⟨"ts_res",.fresh⟩))),cls (σ ⟨"id_authnrequest",.fresh⟩)] =
    [cls sp,cls idp,cls cid,cls (pair res (pair url ts)),cls ida] at data
  simp only [List.cons.injEq,and_true] at data
  by_cases idpComp : Comp (tr := tr) (cls (σ ⟨"IdP",.pub⟩))
  · rw [data.2.1] at idpComp
    obtain ⟨u,bad⟩ := idpComp
    obtain ⟨v,registered⟩ := (ServiceProviderSession.session adm fire).1
    rw [data.1,data.2.1] at registered
    exact .inr ⟨idp,built,u,v,bad,registered⟩
  obtain ⟨client,owner⟩ := ServiceResource.account fire
  by_cases clientComp : Comp (tr := tr) (cls client.term)
  · obtain ⟨u,bad⟩ := clientComp
    obtain ⟨v,assigned⟩ := owner
    rw [data.2.2.1] at assigned
    exact .inl (.inr ⟨client.term,client.built,u,v,bad,assigned⟩)
  · apply Or.inl (Or.inl ?_)
    rintro ⟨u,known⟩
    have timestamp := subEq data.2.2.2.1 [1,1] (x := σ ⟨"ts_res",.fresh⟩) (y := ts) rfl rfl
    change tr.actionOccursAt (row "K" [cls ts]) u at known
    rw [← timestamp] at known
    exact ServiceResource.timestamp adm fire owner clientComp idpComp known

#tamarin_check_axioms proof
end SAML_signed_norelaystate_weakid_ClientSP.sec_SP_Client_Resource_Secrecy
