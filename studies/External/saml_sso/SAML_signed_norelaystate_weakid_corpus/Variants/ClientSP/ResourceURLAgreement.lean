import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.ResourceURLOrigin

namespace SAML_signed_norelaystate_weakid.ResourceURL
open Tamarin.Semantics GroundExecution Envelope TLS Identity
variable {tr : Trace FV PV E}

theorem request (adm : SamlClientSP.commonTheory.IsAdmissibleTrace tr) {t σ} (σfire : FiringAt T tr t R[27] σ)
    (spHonest : ¬ Comp (tr := tr) (cls (σ ⟨"SP",.pub⟩))) (idpHonest : ¬ Comp (tr := tr) (cls (σ ⟨"IdP",.pub⟩))) :
    ∃ v, tr.actionOccursAt (row "Client_Resource_Request" [cls (σ ⟨"C",.pub⟩),cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"client_session_id",.fresh⟩),cls (σ ⟨"url",.pub⟩)]) v := by
  obtain ⟨a,_,afire,aC,aSP,aSession,aURL⟩ := forwarded adm σfire idpHonest
  obtain ⟨ep,he,b,bTime,bLt,bfire,bEq⟩ := afire.origin R[25].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[24],R[24].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace bEq := congrArg (fun f : GFact FV PV E => f.args) bEq
  change [cls (b ⟨"C",.pub⟩),cls (b ⟨"SP",.pub⟩),cls (b ⟨"client_session_id",.fresh⟩),cls (b ⟨"tls_session_id_C_SP",.fresh⟩)] = [cls (a ⟨"C",.pub⟩),cls (a ⟨"SP",.pub⟩),cls (a ⟨"client_session_id",.fresh⟩),cls (a ⟨"tls_session_id_C_SP",.fresh⟩)] at bEq
  simp only [List.cons.injEq,and_true] at bEq
  have bC := bEq.1.trans aC
  have bSP := bEq.2.1.trans aSP
  have bSession := bEq.2.2.1.trans aSession
  have started := client bfire R[24].premises[3] (List.getElem_mem ..) rfl rfl
  change Start (tr := tr) (cls (b ⟨"C",.pub⟩)) (cls (b ⟨"SP",.pub⟩)) (cls (b ⟨"tls_session_id_C_SP",.fresh⟩)) at started
  rw [bC,bSP,bEq.2.2.2] at started
  obtain ⟨d,_,dfire,sid,dURL⟩ := redirectAtClient adm.1 afire started spHonest
  rw [← sid] at started
  obtain ⟨z,_,zfire,zSid,zURL,_⟩ := requestAtProvider adm.1 dfire started (Resource.redirectHonest adm σfire)
  have packet := RedirectSession.sameRequest adm.1
    (a := R[24].actions[2].args[0].inst b) (b := R[24].actions[2].args[0].inst z)
    (bfire.action R[24].actions[2] (List.getElem_mem ..)) (zfire.action R[24].actions[2] (List.getElem_mem ..))
    rfl rfl (bEq.2.2.2.trans (sid.symm.trans zSid.symm))
  have orig := subEq packet [2,1] (x := b ⟨"url",.pub⟩) (y := z ⟨"url",.pub⟩) rfl rfl
  have data := orig.trans (zURL.trans (dURL.trans aURL))
  have event := bfire.action R[24].actions[1] (List.getElem_mem ..)
  change tr.actionOccursAt (row "Client_Resource_Request" [cls (b ⟨"C",.pub⟩),cls (b ⟨"SP",.pub⟩),cls (b ⟨"client_session_id",.fresh⟩),cls (b ⟨"url",.pub⟩)]) bTime at event
  rw [bC,bSP,bSession,data] at event
  exact ⟨bTime,event⟩

theorem agreement (adm : SamlClientSP.commonTheory.IsAdmissibleTrace tr) {t σ} (fire : FiringAt T tr t R[20] σ)
    {agent} (owner : Assigned tr agent (cls (σ ⟨"clientID",.fresh⟩))) (clientHonest : ¬ Comp (tr := tr) agent)
    (idpHonest : ¬ Comp (tr := tr) (cls (σ ⟨"IdP",.pub⟩))) :
    ∃ sid : Value T.sig, ∃ k l,
      tr.actionOccursAt (row "Client_Resource_Request" [agent,cls (σ ⟨"SP",.pub⟩),cls sid.term,cls (σ ⟨"url",.pub⟩)]) k ∧
      tr.actionOccursAt (row "Client_Artifact_Redirect" [agent,cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩),cls sid.term,cls (σ ⟨"IdP",.pub⟩)]) l := by
  obtain ⟨τ,l,before,actor,sp,idp,agentIdp,_,url⟩ := ServiceResource.redirectOnClientSP adm fire owner clientHonest idpHonest
  obtain ⟨k,resource⟩ := request adm before (sp ▸ (ServiceProviderSession.session adm fire).2.1)
    (idp ▸ idpHonest)
  have event := before.action R[27].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "Client_Artifact_Redirect" [cls (τ ⟨"C",.pub⟩),cls (τ ⟨"SP",.pub⟩),
    cls (τ ⟨"IdP",.pub⟩),cls (τ ⟨"client_session_id",.fresh⟩),cls (τ ⟨"Agent",.pub⟩)]) l at event
  rw [actor,sp,idp,agentIdp] at event
  rw [actor,sp,url] at resource
  exact ⟨⟨τ ⟨"client_session_id",.fresh⟩,T.built_term (by intro h; contradiction) before.sorted
    (.var ⟨"client_session_id",.fresh⟩) (by decide +kernel)⟩,k,l,resource,event⟩

end SAML_signed_norelaystate_weakid.ResourceURL
