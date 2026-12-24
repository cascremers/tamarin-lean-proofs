import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.SPIdP.SignedRequests

open SAML_signed_norelaystate_weakid

namespace SAML_signed_norelaystate_weakid_SPIdP.sec_IdP_SP_Weak_Agreement
open Tamarin.Semantics GroundExecution Envelope TLS SignedRequests

theorem proof : SAML_signed_norelaystate_weakid_SPIdP.sec_IdP_SP_Weak_Agreement := by
  intro tr adm θ _ I hI S _ cid _ ida ha mh _ idr _ t seen
  obtain ⟨ep,he,σ,σfire,actEq⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[23],R[23].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  replace actEq := congrArg (fun f : GFact FV PV E => f.args) actEq
  change [cls (σ ⟨"IdP",.pub⟩),cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"clientID",.fresh⟩),cls (σ ⟨"id_authnrequest",.fresh⟩),cls (σ ⟨"messageHandle",.fresh⟩),cls (σ ⟨"id_artifactresolve",.fresh⟩)] = [cls I,cls S,cls cid,cls ida,cls mh,cls idr] at actEq
  simp only [List.cons.injEq,and_true] at actEq
  by_cases bad : Comp (tr := tr) (cls (σ ⟨"SP",.pub⟩))
  · rw [actEq.2.1] at bad
    exact .inr bad
  left
  obtain ⟨τ,u,_,τfire,sp,idp,_,handle⟩ := resolution adm.1 σfire bad
  have peer := τfire.action R[19].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "SP_Resource_Request_With_Artifact" [cls (τ ⟨"SP",.pub⟩),cls (τ ⟨"IdP",.pub⟩),cls (τ ⟨"id_authnrequest",.fresh⟩),cls (τ ⟨"messageHandle",.fresh⟩)]) u at peer
  rw [sp,idp,handle,actEq.2.1,actEq.1,actEq.2.2.2.2.1] at peer
  exact ⟨τ ⟨"id_authnrequest",.fresh⟩, T.built_term (by intro h; contradiction) τfire.sorted (.var ⟨"id_authnrequest",.fresh⟩) (by decide +kernel),u,peer⟩

#tamarin_check_axioms proof
end SAML_signed_norelaystate_weakid_SPIdP.sec_IdP_SP_Weak_Agreement
