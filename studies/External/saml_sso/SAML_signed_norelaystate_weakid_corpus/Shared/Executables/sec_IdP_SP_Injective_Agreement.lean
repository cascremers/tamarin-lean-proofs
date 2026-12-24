import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Shared.IdpAgreement

open SAML_signed_norelaystate_weakid

namespace SAML_signed_norelaystate_weakid_Executables.sec_IdP_SP_Injective_Agreement
open Tamarin.Semantics GroundExecution Envelope TLS SignedRequests IdpAgreement

theorem proof : SAML_signed_norelaystate_weakid_Executables.sec_IdP_SP_Injective_Agreement := by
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
  obtain ⟨u,peer⟩ := fullRequest adm σfire bad
  rw [actEq.2.1,actEq.1,actEq.2.2.2.1,actEq.2.2.2.2.1] at peer
  refine ⟨u,peer,?_⟩
  rintro ⟨I2,hI2,S2,_,cid2,_,ida2,_,idr2,_,u2,peer2,different⟩
  exact different (finishTime (xs := [cls S,cls cid,cls ida,cls mh,cls idr]) (ys := [cls S2,cls cid2,cls ida2,cls mh,cls idr2]) adm ⟨I,hI⟩ ⟨I2,hI2⟩ seen peer2)

#tamarin_check_axioms proof
end SAML_signed_norelaystate_weakid_Executables.sec_IdP_SP_Injective_Agreement
