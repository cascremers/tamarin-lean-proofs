import External.saml_sso.Shared.Resource
import TamarinDyLean.ProtocolProofs.TaggedMessage

open SAML_signed_norelaystate_weakid

namespace SAML_signed_norelaystate_weakid_ClientSP.sec_Client_Resource_Freshness
open Tamarin.Semantics GroundExecution Envelope TLS Resource

theorem proof : SAML_signed_norelaystate_weakid_ClientSP.sec_Client_Resource_Freshness := by
  intro tr adm θ _ C _ S _ I _ A _ cid _ csid _ url _ res _ ts _ i j ⟨redirect,seen⟩
  obtain ⟨ep,he,σ,σfire,actEq⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[28],R[28].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  replace actEq := congrArg (fun f : GFact FV PV E => f.args) actEq
  change [cls (σ ⟨"C",.pub⟩),cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩),cls (σ ⟨"clientID",.fresh⟩),cls (σ ⟨"client_session_id",.fresh⟩),cls (.app "pair" [σ ⟨"res",.fresh⟩, .app "pair" [σ ⟨"url",.pub⟩, σ ⟨"ts_res",.fresh⟩]])] = [cls C,cls S,cls I,cls cid,cls csid,cls (pair res (pair url ts))] at actEq
  simp only [List.cons.injEq,and_true] at actEq
  rcases resourceResponse adm.1 σfire with corrupt | ⟨τ,u,lt,τfire,sp,tls,resEq,urlEq,tsEq⟩
  · rw [actEq.2.1] at corrupt
    exact Or.inr corrupt
  · obtain ⟨ep,he,w,wTime,wLt,wfire,wEq⟩ := σfire.origin R[28].premises[0] (List.getElem_mem ..)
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
    have before := (redirectFieldsForClientSP adm xfire wfire (xEq.2.2.2.2.2.1.trans (tls.trans wEq.2.2.2.2.symm))).1
    have same := redirectTime adm.1 (a := row "Client_Artifact_Redirect" [cls C,cls S,cls I,cls csid,cls A]) (b := R[27].actions[0].inst E w) rfl rfl (id := cls csid) rfl (congrArg some (wEq.2.2.2.1.trans actEq.2.2.2.2.1))
      redirect (wfire.action R[27].actions[0] (List.getElem_mem ..))
    change i = wTime at same
    subst wTime
    have resF := subEq actEq.2.2.2.2.2 [0] (x := σ ⟨"res",.fresh⟩) (y := res) rfl rfl
    have urlF := subEq actEq.2.2.2.2.2 [1,0] (x := σ ⟨"url",.pub⟩) (y := url) rfl rfl
    have tsF := subEq actEq.2.2.2.2.2 [1,1] (x := σ ⟨"ts_res",.fresh⟩) (y := ts) rfl rfl
    have dataEq : cls (pair (τ ⟨"res",.fresh⟩) (pair (τ ⟨"url",.pub⟩) (τ ⟨"ts_res",.fresh⟩))) = cls (pair res (pair url ts)) := by
      exact pairClassCong (resEq.trans resF) (pairClassCong (urlEq.trans urlF) (tsEq.trans tsF))
    have event := τfire.action R[20].actions[0] (List.getElem_mem ..)
    change tr.actionOccursAt (row "SP_Params_Client" [cls (τ ⟨"SP",.pub⟩),cls (τ ⟨"IdP",.pub⟩),cls (τ ⟨"clientID",.fresh⟩),cls (.app "pair" [τ ⟨"res",.fresh⟩, .app "pair" [τ ⟨"url",.pub⟩, τ ⟨"ts_res",.fresh⟩]]),cls (τ ⟨"id_authnrequest",.fresh⟩)]) _ at event
    rw [sp,actEq.2.1,dataEq] at event
    left
    exact ⟨τ ⟨"IdP",.pub⟩, T.built_term (by intro h; contradiction) τfire.sorted (.var ⟨"IdP",.pub⟩) (by decide +kernel), τ ⟨"clientID",.fresh⟩, T.built_term (by intro h; contradiction) τfire.sorted (.var ⟨"clientID",.fresh⟩) (by decide +kernel), τ ⟨"id_authnrequest",.fresh⟩, T.built_term (by intro h; contradiction) τfire.sorted (.var ⟨"id_authnrequest",.fresh⟩) (by decide +kernel),u,⟨event,Std.lt_trans before xLt⟩,lt⟩

#tamarin_check_axioms proof
end SAML_signed_norelaystate_weakid_ClientSP.sec_Client_Resource_Freshness
