import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.SPIdP.SignedRequests
import TamarinDyLean.ProtocolProofs.TaggedMessage

open SAML_signed_norelaystate_weakid

namespace SAML_signed_norelaystate_weakid_SPIdP.sec_SP_IdP_Authentication_Freshness_Strong
open Tamarin.Semantics GroundExecution Envelope TLS SignedRequests Agreement

theorem proof : SAML_signed_norelaystate_weakid_SPIdP.sec_SP_IdP_Authentication_Freshness_Strong := by
  intro tr adm θ _ S hS I _ cid _ ida _ mh _ idr _ url _ i j ⟨observed,start⟩
  obtain ⟨ep,he,σ,σfire,actEq⟩ := T.firing_of_action adm.1 observed
  change ep ∈ [(R[20],R[20].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  replace actEq := congrArg (fun f : GFact FV PV E => f.args) actEq
  change [cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩),cls (σ ⟨"clientID",.fresh⟩),cls (σ ⟨"id_authnrequest",.fresh⟩),cls (σ ⟨"messageHandle",.fresh⟩),cls (σ ⟨"id_artifactresolve",.fresh⟩)] = [cls S,cls I,cls cid,cls ida,cls mh,cls idr] at actEq
  simp only [List.cons.injEq,and_true] at actEq
  rcases artifactResponse adm.1 σfire with bad | ⟨τ,u,_,τfire,eqI,eqS,eqC,eqA,_,_,_⟩
  · rw [actEq.2.1] at bad
    exact .inr bad
  left
  obtain ⟨ep,he,w,wTime,wLt,wfire,wEq⟩ := σfire.origin R[20].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[19],R[19].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace wEq := congrArg (fun f : GFact FV PV E => f.args) wEq
  change [cls (w ⟨"SP",.pub⟩),cls (w ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [w ⟨"id_authnrequest",.fresh⟩, .app "pair" [w ⟨"SP",.pub⟩, w ⟨"IdP",.pub⟩]]]),cls (w ⟨"url",.pub⟩),cls (.app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [w ⟨"id_artifactresolve",.fresh⟩, .app "pair" [w ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [w ⟨"IdP",.pub⟩, w ⟨"messageHandle",.fresh⟩]]]]]),cls (w ⟨"client_ID_TLS_C_SP",.fresh⟩),cls (w ⟨"client_ID_TLS_SP_IdP",.fresh⟩)] = [cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, σ ⟨"IdP",.pub⟩]]]),cls (σ ⟨"url",.pub⟩),cls (.app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [σ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]]]]),cls (σ ⟨"client_ID_TLS_C_SP",.fresh⟩),cls (σ ⟨"client_ID_TLS_SP_IdP",.fresh⟩)] at wEq
  simp only [List.cons.injEq,and_true] at wEq
  obtain ⟨ep,he,x,xTime,xLt,xfire,xEq⟩ := wfire.origin R[19].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[18],R[18].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace xEq := congrArg (fun f : GFact FV PV E => f.args) xEq
  change [cls (x ⟨"SP",.pub⟩),cls (x ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [x ⟨"id_authnrequest",.fresh⟩, .app "pair" [x ⟨"SP",.pub⟩, x ⟨"IdP",.pub⟩]]]),cls (.pub "NoRelayState".toUTF8)] = [cls (w ⟨"SP",.pub⟩),cls (w ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [w ⟨"id_authnrequest",.fresh⟩, .app "pair" [w ⟨"SP",.pub⟩, w ⟨"IdP",.pub⟩]]]),cls (.pub "NoRelayState".toUTF8)] at xEq
  simp only [List.cons.injEq,and_true] at xEq
  have honest := spHonest (SamlClientSP.ofSPIdP adm) xfire
  rw [xEq.1,wEq.1,← eqS] at honest
  obtain ⟨a,p,atime,ptime,afire,pfire,before,asp,aidp,areq,pc,pi,ps,pa⟩ := beforeAuthentication adm.1 τfire honest
  have earlier := afire.action R[18].actions[1] (List.getElem_mem ..)
  change tr.actionOccursAt (row "SP_Resource_Request" [cls (a ⟨"SP",.pub⟩),cls (a ⟨"IdP",.pub⟩),cls (a ⟨"id_authnrequest",.fresh⟩),cls (a ⟨"url",.pub⟩)]) _ at earlier
  have auth := pfire.action R[22].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "IdP_Client_Authentication" [cls (p ⟨"IdP",.pub⟩),cls (p ⟨"clientID",.fresh⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [p ⟨"id_authnrequest",.fresh⟩, .app "pair" [p ⟨"SP",.pub⟩, p ⟨"IdP",.pub⟩]]])]) _ at auth
  rw [asp,eqS,actEq.1] at earlier
  rw [areq,eqA,actEq.2.2.2.1] at earlier
  have whenEq := IndexedBudget.uniqueTime (T := T) [("New_Id", 0)] [("SP_Resource_Request", 2)]
    (by decide +kernel) (by decide +kernel) adm.1 (cls ida) rfl rfl earlier start
  have req : cls (pair (lit "AuthnRequest") (pair (p ⟨"id_authnrequest",.fresh⟩) (pair (p ⟨"SP",.pub⟩) (p ⟨"IdP",.pub⟩)))) =
      cls (pair (lit "AuthnRequest") (pair ida (pair S I))) :=
    pairClassCong rfl (pairClassCong (pa.trans (eqA.trans actEq.2.2.2.1)) (pairClassCong (ps.trans (eqS.trans actEq.1)) (pi.trans (eqI.trans actEq.2.1))))
  rw [pi,eqI,actEq.2.1,pc,eqC,actEq.2.2.1,req] at auth
  change atime = j at whenEq
  rw [whenEq] at before
  exact ⟨ptime,auth,before⟩

#tamarin_check_axioms proof
end SAML_signed_norelaystate_weakid_SPIdP.sec_SP_IdP_Authentication_Freshness_Strong
