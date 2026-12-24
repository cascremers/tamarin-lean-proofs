import External.saml_sso.Shared.Resolution

open SAML_signed_norelaystate_weakid

namespace SAML_signed_norelaystate_weakid_SPIdP.sec_SP_IdP_Non_Injective_Agreement_Strong
open Tamarin.Semantics GroundExecution Envelope TLS Agreement Resolution

theorem proof : SAML_signed_norelaystate_weakid_SPIdP.sec_SP_IdP_Non_Injective_Agreement_Strong := by
  intro tr adm θ sorted S hS I hI cid hc ida ha mh hm idr hd t seen
  obtain ⟨ep,he,σ,σfire,actEq⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[20],R[20].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  replace actEq := congrArg (fun f : GFact FV PV E => f.args) actEq
  change [cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩),cls (σ ⟨"clientID",.fresh⟩),cls (σ ⟨"id_authnrequest",.fresh⟩),cls (σ ⟨"messageHandle",.fresh⟩),cls (σ ⟨"id_artifactresolve",.fresh⟩)] = [cls S,cls I,cls cid,cls ida,cls mh,cls idr] at actEq
  simp only [List.cons.injEq,and_true] at actEq
  rcases artifactResponse adm.1 σfire with corrupt | ⟨τ,u,lt,τfire,eqI,eqS,eqC,eqA,eqD,eqTLS,eqSecret⟩
  · obtain ⟨v,comp⟩ := corrupt
    rw [actEq.2.1] at comp
    exact Or.inr ⟨v,comp⟩
  · obtain ⟨ep,he,w,wTime,wLt,wfire,wEq⟩ := σfire.origin R[20].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[19],R[19].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    replace wEq := congrArg (fun f : GFact FV PV E => f.args) wEq
    change [cls (w ⟨"SP",.pub⟩),cls (w ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [w ⟨"id_authnrequest",.fresh⟩, .app "pair" [w ⟨"SP",.pub⟩, w ⟨"IdP",.pub⟩]]]),cls (w ⟨"url",.pub⟩),cls (.app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [w ⟨"id_artifactresolve",.fresh⟩, .app "pair" [w ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [w ⟨"IdP",.pub⟩, w ⟨"messageHandle",.fresh⟩]]]]]),cls (w ⟨"client_ID_TLS_C_SP",.fresh⟩),cls (w ⟨"client_ID_TLS_SP_IdP",.fresh⟩)] = [cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, σ ⟨"IdP",.pub⟩]]]),cls (σ ⟨"url",.pub⟩),cls (.app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [σ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]]]]),cls (σ ⟨"client_ID_TLS_C_SP",.fresh⟩),cls (σ ⟨"client_ID_TLS_SP_IdP",.fresh⟩)] at wEq
    simp only [List.cons.injEq,and_true] at wEq
    have resolve := subEq wEq.2.2.2.2.1 [1, 0] (x := w ⟨"id_artifactresolve",.fresh⟩) (y := σ ⟨"id_artifactresolve",.fresh⟩) rfl rfl
    have handle := subEq wEq.2.2.2.2.1 [1, 1, 1, 1, 1] (x := w ⟨"messageHandle",.fresh⟩) (y := σ ⟨"messageHandle",.fresh⟩) rfl rfl
    have handleEq := handleFromRequest (SamlClientSP.ofSPIdP adm) τfire wfire (eqTLS.trans wEq.2.2.2.2.2.2.symm) (eqD.trans resolve.symm)
    have event := τfire.action R[23].actions[1] (List.getElem_mem ..)
    change tr.actionOccursAt (row "IdP_Params" [cls (τ ⟨"IdP",.pub⟩),cls (τ ⟨"SP",.pub⟩),cls (τ ⟨"clientID",.fresh⟩),cls (τ ⟨"id_authnrequest",.fresh⟩),cls (τ ⟨"messageHandle",.fresh⟩),cls (τ ⟨"id_artifactresolve",.fresh⟩)]) _ at event
    rw [eqI,actEq.2.1,eqS,actEq.1,eqC,actEq.2.2.1,eqA,actEq.2.2.2.1,handleEq,handle,actEq.2.2.2.2.1,eqD,actEq.2.2.2.2.2] at event
    exact Or.inl ⟨u,event⟩

#tamarin_check_axioms proof
end SAML_signed_norelaystate_weakid_SPIdP.sec_SP_IdP_Non_Injective_Agreement_Strong
