import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.ClientResource

open SAML_signed_norelaystate_weakid

namespace SAML_signed_norelaystate_weakid_ClientSP.sec_Client_Resource_Authenticity
open Tamarin.Semantics GroundExecution Envelope TLS Identity ClientFinishEvidence

theorem proof : SAML_signed_norelaystate_weakid_ClientSP.sec_Client_Resource_Authenticity := by
  intro tr adm θ _ C hC S _ I hI cid _ csid _ url _ res _ ts _ t seen
  obtain ⟨ep,he,σ,σfire,actEq⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[28],R[28].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  replace actEq := congrArg (fun f : GFact FV PV E => f.args) actEq
  change [cls (σ ⟨"C",.pub⟩),cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩),cls (σ ⟨"clientID",.fresh⟩),cls (σ ⟨"client_session_id",.fresh⟩),cls (.app "pair" [σ ⟨"res",.fresh⟩, .app "pair" [σ ⟨"url",.pub⟩, σ ⟨"ts_res",.fresh⟩]])] = [cls C,cls S,cls I,cls cid,cls csid,cls (pair res (pair url ts))] at actEq
  simp only [List.cons.injEq,and_true] at actEq
  rcases finishOnClientSP adm σfire with bad | ⟨bad,registered⟩ | ⟨τ,u,τfire,sp,idp,idEq,resEq,urlEq,tsEq⟩
  · rw [actEq.2.1] at bad
    exact .inl (.inr bad)
  · rw [actEq.2.2.1] at bad
    rw [actEq.2.1,actEq.2.2.1] at registered
    obtain ⟨q,hq⟩ := bad
    obtain ⟨v,hv⟩ := registered
    exact .inr ⟨I,hI,q,v,hq,hv⟩
  · have resF := subEq actEq.2.2.2.2.2 [0] (x := σ ⟨"res",.fresh⟩) (y := res) rfl rfl
    have urlF := subEq actEq.2.2.2.2.2 [1,0] (x := σ ⟨"url",.pub⟩) (y := url) rfl rfl
    obtain ⟨v,reg⟩ := ClientResource.originOnClientSP adm σfire τfire idEq
    rw [actEq.1,sp,actEq.2.1,idEq,actEq.2.2.2.1,resEq,resF,urlEq,urlF] at reg
    exact Or.inl (Or.inl ⟨v,reg⟩)

#tamarin_check_axioms proof
end SAML_signed_norelaystate_weakid_ClientSP.sec_Client_Resource_Authenticity
