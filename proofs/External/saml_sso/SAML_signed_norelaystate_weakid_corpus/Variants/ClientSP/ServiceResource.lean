import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.HandlePresentation
import External.saml_sso.Shared.ServiceProviderSession
import External.saml_sso.Shared.Resolution
import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.ResourceTimestamp

namespace SAML_signed_norelaystate_weakid.ServiceResource
open Tamarin.Semantics GroundExecution Envelope TLS Identity
variable {tr : Trace FV PV E}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem account {t σ} (σfire : FiringAt T tr t R[20] σ) :
    ∃ client : Value T.sig, Assigned tr (cls client.term) (cls (σ ⟨"clientID",.fresh⟩)) := by
  obtain ⟨ep,he,x,v,_,xfire,eq⟩ := σfire.origin R[20].premises[2] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[0]),(R[9],R[9].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  all_goals
    have same := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) eq)
    change cls (x ⟨"clientID",.fresh⟩) = cls (σ ⟨"clientID",.fresh⟩) at same
    refine ⟨⟨x ⟨"C",.pub⟩,T.built_term (by intro h; contradiction) xfire.sorted (.var ⟨"C",.pub⟩) (by decide +kernel)⟩,?_⟩
    rw [← same]
  · exact assigned xfire R[8].premises[2] (List.getElem_mem ..) rfl rfl
  · exact assigned xfire R[9].premises[2] (List.getElem_mem ..) rfl rfl

theorem redirectOnClientSP (adm : SamlClientSP.commonTheory.IsAdmissibleTrace tr) {t σ} (σfire : FiringAt T tr t R[20] σ)
    {agent} (owner : Assigned tr agent (cls (σ ⟨"clientID",.fresh⟩))) (clientHonest : ¬ Comp (tr := tr) agent)
    (idpHonest : ¬ Comp (tr := tr) (cls (σ ⟨"IdP",.pub⟩))) :
    ∃ τ u, FiringAt T tr u R[27] τ ∧ cls (τ ⟨"C",.pub⟩) = agent ∧ cls (τ ⟨"SP",.pub⟩) = cls (σ ⟨"SP",.pub⟩) ∧
      cls (τ ⟨"IdP",.pub⟩) = cls (σ ⟨"IdP",.pub⟩) ∧ cls (τ ⟨"Agent",.pub⟩) = cls (σ ⟨"IdP",.pub⟩) ∧
      cls (τ ⟨"tls_session_id_C_SP",.fresh⟩) = cls (σ ⟨"client_ID_TLS_C_SP",.fresh⟩) ∧ cls (τ ⟨"url",.pub⟩) = cls (σ ⟨"url",.pub⟩) := by
  obtain corrupt | ⟨z,_,_,zfire,zI,zS,zID,_,zResolve,zTLS,_⟩ := Agreement.artifactResponse adm.1 σfire
  · exact (idpHonest corrupt).elim
  obtain ⟨ep,he,w,wTime,wLt,wfire,wEq⟩ := σfire.origin R[20].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[19],R[19].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace wEq := congrArg (fun f : GFact FV PV E => f.args) wEq
  change [cls (w ⟨"SP",.pub⟩),cls (w ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [w ⟨"id_authnrequest",.fresh⟩, .app "pair" [w ⟨"SP",.pub⟩, w ⟨"IdP",.pub⟩]]]),cls (w ⟨"url",.pub⟩),cls (.app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [w ⟨"id_artifactresolve",.fresh⟩, .app "pair" [w ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [w ⟨"IdP",.pub⟩, w ⟨"messageHandle",.fresh⟩]]]]]),cls (w ⟨"client_ID_TLS_C_SP",.fresh⟩),cls (w ⟨"client_ID_TLS_SP_IdP",.fresh⟩)] = [cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, σ ⟨"IdP",.pub⟩]]]),cls (σ ⟨"url",.pub⟩),cls (.app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [σ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]]]]),cls (σ ⟨"client_ID_TLS_C_SP",.fresh⟩),cls (σ ⟨"client_ID_TLS_SP_IdP",.fresh⟩)] at wEq
  simp only [List.cons.injEq,and_true] at wEq
  obtain ⟨ep,he,x,xTime,xLt,xfire,xEq⟩ := zfire.origin R[23].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace xEq := congrArg (fun f : GFact FV PV E => f.args) xEq
  change [cls (x ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [x ⟨"id_authnrequest",.fresh⟩, .app "pair" [x ⟨"SP",.pub⟩, x ⟨"IdP",.pub⟩]]]),cls (.app "pair" [.pub "Artifact".toUTF8, .app "pair" [x ⟨"IdP",.pub⟩, x ⟨"messageHandle",.fresh⟩]]),cls (x ⟨"clientID",.fresh⟩)] = [cls (z ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [z ⟨"id_authnrequest",.fresh⟩, .app "pair" [z ⟨"SP",.pub⟩, z ⟨"IdP",.pub⟩]]]),cls (.app "pair" [.pub "Artifact".toUTF8, .app "pair" [z ⟨"IdP",.pub⟩, z ⟨"messageHandle",.fresh⟩]]),cls (z ⟨"clientID",.fresh⟩)] at xEq
  simp only [List.cons.injEq,and_true] at xEq
  have rid := subEq wEq.2.2.2.2.1 [1,0] (x := w ⟨"id_artifactresolve",.fresh⟩) (y := σ ⟨"id_artifactresolve",.fresh⟩) rfl rfl
  have handleZW := Resolution.handleFromRequest adm zfire wfire (zTLS.trans wEq.2.2.2.2.2.2.symm) (zResolve.trans rid.symm)
  have handleXZ := subEq xEq.2.2.1 [1,1] (x := x ⟨"messageHandle",.fresh⟩) (y := z ⟨"messageHandle",.fresh⟩) rfl rfl
  have issuer : Handles.issuer x = cls (σ ⟨"IdP",.pub⟩) := xEq.1.trans zI
  have service : Handles.service x = cls (σ ⟨"SP",.pub⟩) :=
    (subEq xEq.2.1 [1,1,0] (x := x ⟨"SP",.pub⟩) (y := z ⟨"SP",.pub⟩) rfl rfl).trans zS
  have sourceID := xEq.2.2.2.trans zID
  obtain ⟨τ,u,τfire,agentEq,sp,idp,agentIdp,tls,url⟩ := Handles.presentation adm.1 xfire (sourceID ▸ owner)
    clientHonest (service ▸ (ServiceProviderSession.session adm σfire).2.1) (issuer ▸ idpHonest) wfire (handleXZ.trans handleZW).symm
  exact ⟨τ,u,τfire,agentEq,sp.trans service,idp.trans issuer,agentIdp.trans issuer,tls.trans wEq.2.2.2.2.2.1,url.trans wEq.2.2.2.1⟩

theorem timestamp (adm : SamlClientSP.commonTheory.IsAdmissibleTrace tr) {t σ} (fire : FiringAt T tr t R[20] σ)
    {agent} (owner : Assigned tr agent (cls (σ ⟨"clientID",.fresh⟩))) (clientHonest : ¬ Comp (tr := tr) agent)
    (idpHonest : ¬ Comp (tr := tr) (cls (σ ⟨"IdP",.pub⟩))) {u} :
    ¬ tr.actionOccursAt (row "K" [cls (σ ⟨"ts_res",.fresh⟩)]) u := by
  obtain ⟨τ,_,before,actor,_,_,_,tls,_⟩ := redirectOnClientSP adm fire owner clientHonest idpHonest
  have started := client before R[27].premises[2] (List.getElem_mem ..) rfl rfl
  change Start (tr := tr) (cls (τ ⟨"C",.pub⟩)) (cls (τ ⟨"SP",.pub⟩)) (cls (τ ⟨"tls_session_id_C_SP",.fresh⟩)) at started
  rw [actor,tls] at started
  exact ResourceChannel.secretOnSession adm.1 fire clientHonest started

theorem redirect (adm : T.IsAdmissibleTrace tr) {t σ} (σfire : FiringAt T tr t R[20] σ)
    {agent} (owner : Assigned tr agent (cls (σ ⟨"clientID",.fresh⟩))) (clientHonest : ¬ Comp (tr := tr) agent)
    (idpHonest : ¬ Comp (tr := tr) (cls (σ ⟨"IdP",.pub⟩))) :
    ∃ τ u, FiringAt T tr u R[27] τ ∧ cls (τ ⟨"C",.pub⟩) = agent ∧ cls (τ ⟨"SP",.pub⟩) = cls (σ ⟨"SP",.pub⟩) ∧
      cls (τ ⟨"IdP",.pub⟩) = cls (σ ⟨"IdP",.pub⟩) ∧ cls (τ ⟨"Agent",.pub⟩) = cls (σ ⟨"IdP",.pub⟩) ∧
      cls (τ ⟨"tls_session_id_C_SP",.fresh⟩) = cls (σ ⟨"client_ID_TLS_C_SP",.fresh⟩) ∧ cls (τ ⟨"url",.pub⟩) = cls (σ ⟨"url",.pub⟩) :=
  redirectOnClientSP (SamlClientSP.ofExecutables adm) σfire owner clientHonest idpHonest

end SAML_signed_norelaystate_weakid.ServiceResource
