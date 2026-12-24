import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.ResourceURLMessages

namespace SAML_signed_norelaystate_weakid.ResourceURL
open Tamarin.Semantics GroundExecution Envelope TLS Identity
variable {tr : Trace FV PV E}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem idpSession (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {t u σ τ}
    (first : FiringAt T tr t R[21] σ) (second : FiringAt T tr u R[21] τ)
    (same : cls (σ ⟨"auth_session",.fresh⟩) = cls (τ ⟨"auth_session",.fresh⟩)) :
    cls (σ ⟨"tls_session_id_C_IdP",.fresh⟩) = cls (τ ⟨"tls_session_id_C_IdP",.fresh⟩) := by
  have started := first.action R[21].actions[0] (List.getElem_mem ..)
  have response := first.action R[21].actions[1] (List.getElem_mem ..)
  have time : t = u := by
    apply second.timeOfObservedActions (x := cls (σ ⟨"auth_session",.fresh⟩)) (by decide +kernel) _ _ started
    · rw [same]
      exact List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[21].premises) (n := 4) (by decide))
    · intro g inst labels
      obtain ⟨ep,mem,ρ,rfl,_⟩ := T.emitter_of_instance inst (labels _ started)
      change ep ∈ [(R[21],R[21].actions[0])] at mem
      obtain rfl := List.mem_singleton.mp mem
      have present := labels _ response
      change R[21].actions[1].inst E σ ∈ [R[21].actions[0].inst E ρ,R[21].actions[1].inst E ρ] at present
      simp only [List.mem_cons,List.not_mem_nil,or_false] at present
      rcases present with wrong | eq
      · exact False.elim ((by decide : "Https_Response" ≠ "Start_IdP") (congrArg Fact.name wrong))
      · have packet := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
        have challenge := subEq packet [1,1,1,1] (x := σ ⟨"auth_session",.fresh⟩) (y := ρ ⟨"auth_session",.fresh⟩) rfl rfl
        rw [challenge]
        exact List.mem_map_of_mem (f := Fact.inst E ρ) (List.getElem_mem (l := R[21].premises) (n := 4) (by decide))
  subst u
  have eq := Theory.sameTimeAction valid "Https_Response" (by decide +kernel) rfl rfl response
    (second.action R[21].actions[1] (List.getElem_mem ..))
  exact subEq (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)) [0] rfl rfl

/-- Identify the original browser URL after it has returned through the IdP. -/
theorem forwarded (adm : SamlClientSP.commonTheory.IsAdmissibleTrace tr) {t σ} (σfire : FiringAt T tr t R[27] σ)
    (idpHonest : ¬ Comp (tr := tr) (cls (σ ⟨"IdP",.pub⟩))) :
    ∃ a v, FiringAt T tr v R[25] a ∧ cls (a ⟨"C",.pub⟩) = cls (σ ⟨"C",.pub⟩) ∧ cls (a ⟨"SP",.pub⟩) = cls (σ ⟨"SP",.pub⟩) ∧
      cls (a ⟨"client_session_id",.fresh⟩) = cls (σ ⟨"client_session_id",.fresh⟩) ∧ cls (a ⟨"url",.pub⟩) = cls (σ ⟨"url",.pub⟩) := by
  obtain ⟨ep,he,w,wTime,wLt,wfire,wEq⟩ := σfire.origin R[27].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[26],R[26].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace wEq := congrArg (fun f : GFact FV PV E => f.args) wEq
  change [cls (w ⟨"C",.pub⟩),cls (w ⟨"SP",.pub⟩),cls (w ⟨"IdP",.pub⟩),cls (w ⟨"client_session_id",.fresh⟩),cls (w ⟨"tls_session_id_C_IdP_1",.fresh⟩)] = [cls (σ ⟨"C",.pub⟩),cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩),cls (σ ⟨"client_session_id",.fresh⟩),cls (σ ⟨"tls_session_id_C_IdP",.fresh⟩)] at wEq
  simp only [List.cons.injEq,and_true] at wEq
  obtain ⟨ep,he,x,xTime,xLt,xfire,xEq⟩ := wfire.origin R[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[25],R[25].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace xEq := congrArg (fun f : GFact FV PV E => f.args) xEq
  change [cls (x ⟨"C",.pub⟩),cls (x ⟨"SP",.pub⟩),cls (x ⟨"IdP",.pub⟩),cls (x ⟨"client_session_id",.fresh⟩),cls (x ⟨"tls_session_id_C_IdP",.fresh⟩)] = [cls (w ⟨"C",.pub⟩),cls (w ⟨"SP",.pub⟩),cls (w ⟨"IdP",.pub⟩),cls (w ⟨"client_session_id",.fresh⟩),cls (w ⟨"tls_session_id_C_IdP",.fresh⟩)] at xEq
  simp only [List.cons.injEq,and_true] at xEq
  have consentTLS := client wfire R[26].premises[4] (List.getElem_mem ..) rfl rfl
  change Start (tr := tr) (cls (w ⟨"C",.pub⟩)) (cls (w ⟨"IdP",.pub⟩)) (cls (w ⟨"tls_session_id_C_IdP_1",.fresh⟩)) at consentTLS
  rw [wEq.1,wEq.2.2.1,wEq.2.2.2.2] at consentTLS
  obtain ⟨y,_,yfire,ytls,url,_⟩ := artifactAtClient adm.1 σfire consentTLS idpHonest
  obtain ⟨ep,he,z,zTime,zLt,zfire,zEq⟩ := yfire.origin R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[21],R[21].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace zEq := congrArg (fun f : GFact FV PV E => f.args) zEq
  change [cls (z ⟨"IdP",.pub⟩),cls (z ⟨"url",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [z ⟨"id_authnrequest",.fresh⟩, .app "pair" [z ⟨"SP",.pub⟩, z ⟨"IdP",.pub⟩]]]),cls (z ⟨"auth_session",.fresh⟩)] = [cls (y ⟨"IdP",.pub⟩),cls (y ⟨"url",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [y ⟨"id_authnrequest",.fresh⟩, .app "pair" [y ⟨"SP",.pub⟩, y ⟨"IdP",.pub⟩]]]),cls (y ⟨"auth_session",.fresh⟩)] at zEq
  simp only [List.cons.injEq,and_true] at zEq
  have firstTLS := client xfire R[25].premises[3] (List.getElem_mem ..) rfl rfl
  change Start (tr := tr) (cls (x ⟨"C",.pub⟩)) (cls (x ⟨"IdP",.pub⟩)) (cls (x ⟨"tls_session_id_C_IdP",.fresh⟩)) at firstTLS
  rw [xEq.1,wEq.1,xEq.2.2.1,wEq.2.2.1,xEq.2.2.2.2] at firstTLS
  have honest := Resource.redirectHonest adm σfire
  obtain ⟨b,_,bfire,sid,_,challenge⟩ := challengeAtClient adm.1 wfire firstTLS idpHonest
  obtain ⟨_,q,_,qfire,qtls,auth⟩ := Consent.consentEvidence adm.1 yfire (ytls ▸ consentTLS) honest
  have consentPacket := RedirectSession.sameRequest adm.1
    (a := R[26].actions[0].args[0].inst q) (b := R[26].actions[0].args[0].inst w)
    (qfire.action R[26].actions[0] (List.getElem_mem ..)) (wfire.action R[26].actions[0] (List.getElem_mem ..))
    rfl rfl (qtls.trans (ytls.trans wEq.2.2.2.2.symm))
  have consent := subEq consentPacket [2,1,1,1,1,1] (x := q ⟨"auth_session",.fresh⟩) (y := w ⟨"auth_session",.fresh⟩) rfl rfl
  have sameTLS := idpSession adm.1 zfire bfire (zEq.2.2.2.trans (auth.symm.trans (consent.trans challenge.symm)))
  rw [← sid,← sameTLS] at firstTLS
  obtain ⟨a,_,afire,tls,data,_⟩ := requestAtIdp adm.1 zfire firstTLS honest
  have packet := RedirectSession.sameRequest adm.1
    (a := R[25].actions[0].args[0].inst x) (b := R[25].actions[0].args[0].inst a)
    (xfire.action R[25].actions[0] (List.getElem_mem ..)) (afire.action R[25].actions[0] (List.getElem_mem ..))
    rfl rfl (xEq.2.2.2.2.trans (sid.symm.trans (sameTLS.symm.trans tls.symm)))
  have browserURL := subEq packet [2,1,0] (x := x ⟨"url",.pub⟩) (y := a ⟨"url",.pub⟩) rfl rfl
  exact ⟨x,xTime,xfire,xEq.1.trans wEq.1,xEq.2.1.trans wEq.2.1,
    xEq.2.2.2.1.trans wEq.2.2.2.1,browserURL.trans (data.trans (zEq.2.1.trans url))⟩

end SAML_signed_norelaystate_weakid.ResourceURL
