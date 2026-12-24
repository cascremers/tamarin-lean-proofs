import External.saml_sso.Shared.Resolution
import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.HandleAllocation
import External.saml_sso.Shared.ClientRegistration
import TamarinDyLean.ProtocolProofs.TaggedMessage

namespace SAML_signed_norelaystate_weakid.ClientFinishEvidence
open Tamarin.Semantics GroundExecution Envelope TLS Identity Resource Consent Agreement ClientRegistration
variable {tr : Trace FV PV E}

theorem finishOnClientSP (adm : SamlClientSP.commonTheory.IsAdmissibleTrace tr) {t σ} (σfire : FiringAt T tr t R[28] σ) :
    Comp (tr := tr) (cls (σ ⟨"SP",.pub⟩)) ∨
    (Comp (tr := tr) (cls (σ ⟨"IdP",.pub⟩)) ∧ Registered tr (cls (σ ⟨"SP",.pub⟩)) (cls (σ ⟨"IdP",.pub⟩))) ∨
    ∃ τ u, FiringAt T tr u R[20] τ ∧
      cls (τ ⟨"SP",.pub⟩) = cls (σ ⟨"SP",.pub⟩) ∧
      cls (τ ⟨"IdP",.pub⟩) = cls (σ ⟨"IdP",.pub⟩) ∧
      cls (τ ⟨"clientID",.fresh⟩) = cls (σ ⟨"clientID",.fresh⟩) ∧
      cls (τ ⟨"res",.fresh⟩) = cls (σ ⟨"res",.fresh⟩) ∧
      cls (τ ⟨"url",.pub⟩) = cls (σ ⟨"url",.pub⟩) ∧
      cls (τ ⟨"ts_res",.fresh⟩) = cls (σ ⟨"ts_res",.fresh⟩) := by
  rcases finishRegistration adm.1 σfire with bad | registered
  · exact Or.inl bad
  by_cases badIdP : Comp (tr := tr) (cls (σ ⟨"IdP",.pub⟩))
  · exact Or.inr (Or.inl ⟨badIdP,registered⟩)
  rcases resourceResponse adm.1 σfire with bad | ⟨τ,u,_,τfire,sp,tls,resEq,urlEq,tsEq⟩
  · exact Or.inl bad
  obtain ⟨ep,he,w,wTime,wLt,wfire,wEq⟩ := σfire.origin R[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[27],R[27].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace wEq := congrArg (fun f : GFact FV PV E => f.args) wEq
  change [cls (w ⟨"C",.pub⟩),cls (w ⟨"SP",.pub⟩),cls (w ⟨"IdP",.pub⟩),cls (w ⟨"client_session_id",.fresh⟩),cls (w ⟨"tls_session_id_C_SP",.fresh⟩)] = [cls (σ ⟨"C",.pub⟩),cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩),cls (σ ⟨"client_session_id",.fresh⟩),cls (σ ⟨"tls_session_id_C_SP",.fresh⟩)] at wEq
  simp only [List.cons.injEq,and_true] at wEq
  obtain ⟨ep,he,x,xTime,xLt,xfire,xEq⟩ := τfire.origin R[20].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[19],R[19].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace xEq := congrArg (fun f : GFact FV PV E => f.args) xEq
  change [cls (x ⟨"SP",.pub⟩),cls (x ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [x ⟨"id_authnrequest",.fresh⟩, .app "pair" [x ⟨"SP",.pub⟩, x ⟨"IdP",.pub⟩]]]),cls (x ⟨"url",.pub⟩),cls (.app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [x ⟨"id_artifactresolve",.fresh⟩, .app "pair" [x ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [x ⟨"IdP",.pub⟩, x ⟨"messageHandle",.fresh⟩]]]]]),cls (x ⟨"client_ID_TLS_C_SP",.fresh⟩),cls (x ⟨"client_ID_TLS_SP_IdP",.fresh⟩)] = [cls (τ ⟨"SP",.pub⟩),cls (τ ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [τ ⟨"id_authnrequest",.fresh⟩, .app "pair" [τ ⟨"SP",.pub⟩, τ ⟨"IdP",.pub⟩]]]),cls (τ ⟨"url",.pub⟩),cls (.app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [τ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [τ ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [τ ⟨"IdP",.pub⟩, τ ⟨"messageHandle",.fresh⟩]]]]]),cls (τ ⟨"client_ID_TLS_C_SP",.fresh⟩),cls (τ ⟨"client_ID_TLS_SP_IdP",.fresh⟩)] at xEq
  simp only [List.cons.injEq,and_true] at xEq
  obtain ⟨_,artifact,requestHandle⟩ := redirectFieldsForClientSP adm xfire wfire (xEq.2.2.2.2.2.1.trans (tls.trans wEq.2.2.2.2.symm))
  rcases redirectWithHandle adm wfire with bad | ⟨y,yt,yfire,yidp,yagent,browserHandle,owner⟩
  · exact False.elim (badIdP (wEq.2.2.1 ▸ bad))
  have idp : cls (τ ⟨"IdP",.pub⟩) = cls (σ ⟨"IdP",.pub⟩) :=
    xEq.2.1.symm.trans (artifact.trans (yagent.symm.trans (yidp.trans wEq.2.2.1)))
  rcases artifactResponse adm.1 τfire with bad | ⟨p,pt,_,pfire,_,_,pc,_,resolveID,serverTLS,_⟩
  · exact False.elim (badIdP (idp ▸ bad))
  obtain ⟨ep,he,z,zTime,zLt,zfire,zEq⟩ := pfire.origin R[23].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace zEq := congrArg (fun f : GFact FV PV E => f.args) zEq
  change [cls (z ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [z ⟨"id_authnrequest",.fresh⟩, .app "pair" [z ⟨"SP",.pub⟩, z ⟨"IdP",.pub⟩]]]),cls (.app "pair" [.pub "Artifact".toUTF8, .app "pair" [z ⟨"IdP",.pub⟩, z ⟨"messageHandle",.fresh⟩]]),cls (z ⟨"clientID",.fresh⟩)] = [cls (p ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [p ⟨"id_authnrequest",.fresh⟩, .app "pair" [p ⟨"SP",.pub⟩, p ⟨"IdP",.pub⟩]]]),cls (.app "pair" [.pub "Artifact".toUTF8, .app "pair" [p ⟨"IdP",.pub⟩, p ⟨"messageHandle",.fresh⟩]]),cls (p ⟨"clientID",.fresh⟩)] at zEq
  simp only [List.cons.injEq,and_true] at zEq
  have response := yfire.action R[22].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "IdP_Client_Authentication" [cls (y ⟨"IdP",.pub⟩),cls (y ⟨"clientID",.fresh⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [y ⟨"id_authnrequest",.fresh⟩, .app "pair" [y ⟨"SP",.pub⟩, y ⟨"IdP",.pub⟩]]])]) _ at response
  have fromServer := zfire.action R[22].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "IdP_Client_Authentication" [cls (z ⟨"IdP",.pub⟩),cls (z ⟨"clientID",.fresh⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [z ⟨"id_authnrequest",.fresh⟩, .app "pair" [z ⟨"SP",.pub⟩, z ⟨"IdP",.pub⟩]]])]) _ at fromServer
  have rid := subEq xEq.2.2.2.2.1 [1,0] (x := x ⟨"id_artifactresolve",.fresh⟩) (y := τ ⟨"id_artifactresolve",.fresh⟩) rfl rfl
  have handlePX := Resolution.handleFromRequest adm pfire xfire (serverTLS.trans xEq.2.2.2.2.2.2.symm) (resolveID.trans rid.symm)
  have handleZP := subEq zEq.2.2.1 [1,1] (x := z ⟨"messageHandle",.fresh⟩) (y := p ⟨"messageHandle",.fresh⟩) rfl rfl
  have handleYZ := browserHandle.trans ((handleZP.trans (handlePX.trans requestHandle)).symm)
  have whenEq := Handles.allocationTime yfire zfire (by
    rw [handleYZ]
    exact List.mem_map_of_mem (f := Fact.inst E z) (List.getElem_mem (l := R[22].premises) (n := 2) (by decide)))
  have same := Theory.sameTimeAction adm.1 "IdP_Client_Authentication" (by decide +kernel) rfl rfl (whenEq ▸ response) fromServer
  have cidYZ : cls (y ⟨"clientID",.fresh⟩) = cls (z ⟨"clientID",.fresh⟩) :=
    Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) same)
  rw [wEq.1] at owner
  have client := assigned σfire R[28].premises[2] (List.getElem_mem ..) rfl rfl
  have real := sameRegisteredID adm ⟨σ ⟨"C",.pub⟩,T.built_term (by intro h; contradiction) σfire.sorted (.var ⟨"C",.pub⟩) (by decide +kernel)⟩ owner client
  exact Or.inr (Or.inr ⟨τ,u,τfire,sp,idp,pc.symm.trans (zEq.2.2.2.symm.trans (cidYZ.symm.trans real)),resEq,urlEq,tsEq⟩)

theorem finish (adm : T.IsAdmissibleTrace tr) {t σ} (σfire : FiringAt T tr t R[28] σ) :
    Comp (tr := tr) (cls (σ ⟨"SP",.pub⟩)) ∨
    (Comp (tr := tr) (cls (σ ⟨"IdP",.pub⟩)) ∧ Registered tr (cls (σ ⟨"SP",.pub⟩)) (cls (σ ⟨"IdP",.pub⟩))) ∨
    ∃ τ u, FiringAt T tr u R[20] τ ∧
      cls (τ ⟨"SP",.pub⟩) = cls (σ ⟨"SP",.pub⟩) ∧
      cls (τ ⟨"IdP",.pub⟩) = cls (σ ⟨"IdP",.pub⟩) ∧
      cls (τ ⟨"clientID",.fresh⟩) = cls (σ ⟨"clientID",.fresh⟩) ∧
      cls (τ ⟨"res",.fresh⟩) = cls (σ ⟨"res",.fresh⟩) ∧
      cls (τ ⟨"url",.pub⟩) = cls (σ ⟨"url",.pub⟩) ∧
      cls (τ ⟨"ts_res",.fresh⟩) = cls (σ ⟨"ts_res",.fresh⟩) :=
  finishOnClientSP (SamlClientSP.ofExecutables adm) σfire

end SAML_signed_norelaystate_weakid.ClientFinishEvidence
