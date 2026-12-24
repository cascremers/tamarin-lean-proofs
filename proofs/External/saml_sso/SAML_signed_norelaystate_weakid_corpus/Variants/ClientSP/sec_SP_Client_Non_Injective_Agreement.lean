import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.ResourceURLAgreement

open SAML_signed_norelaystate_weakid

namespace SAML_signed_norelaystate_weakid_ClientSP.sec_SP_Client_Non_Injective_Agreement
open Tamarin.Semantics GroundExecution Envelope TLS Identity

theorem proof : SAML_signed_norelaystate_weakid_ClientSP.sec_SP_Client_Non_Injective_Agreement := by
  rintro tr adm θ _ client _ sp _ idp built url _ res _ cid _ ts _ ida _ i j ⟨seen,identity⟩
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
  by_cases clientComp : Comp (tr := tr) (cls client)
  · exact .inl (.inr clientComp)
  have owner : Assigned tr (cls client) (cls cid) := ⟨j,identity⟩
  rw [← data.2.2.1] at owner
  obtain ⟨sid,k,l,requested,redirected⟩ := ResourceURL.agreement adm fire owner clientComp idpComp
  have resourceURL := subEq data.2.2.2.1 [1,0] (x := σ ⟨"url",.pub⟩) (y := url) rfl rfl
  rw [data.1,resourceURL] at requested
  rw [data.1,data.2.1] at redirected
  exact .inl (.inl ⟨sid.term,sid.built,k,l,requested,redirected⟩)

#tamarin_check_axioms proof
end SAML_signed_norelaystate_weakid_ClientSP.sec_SP_Client_Non_Injective_Agreement
