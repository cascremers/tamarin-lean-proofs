import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.SPIdP.SignedRequests

namespace SAML_signed_norelaystate_weakid.IdpAgreement
open Tamarin.Semantics GroundExecution Envelope TLS Identity SignedRequests CausalPredecessor
variable {tr : Trace FV PV E}

theorem fullRequest (adm : T.IsAdmissibleTrace tr) {t σ} (σfire : FiringAt T tr t R[23] σ)
    (honest : ¬ Comp (tr := tr) (cls (σ ⟨"SP",.pub⟩))) : ∃ q, tr.actionOccursAt
      (row "SP_Resource_Request_With_Artifact" [cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩),cls (σ ⟨"id_authnrequest",.fresh⟩),cls (σ ⟨"messageHandle",.fresh⟩)]) q := by
  obtain ⟨τ,u,_,τfire,sp,idp,_,handle⟩ := resolution adm.1 σfire honest
  obtain ⟨a,_,atime,_,afire,_,_,asp,_,aid,_,_,_,_⟩ := beforeAuthentication adm.1 σfire honest
  obtain ⟨ep,he,x,xTime,xLt,xfire,xEq⟩ := τfire.origin R[19].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[18],R[18].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace xEq := congrArg (fun f : GFact FV PV E => f.args) xEq
  change [cls (x ⟨"SP",.pub⟩),cls (x ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [x ⟨"id_authnrequest",.fresh⟩, .app "pair" [x ⟨"SP",.pub⟩, x ⟨"IdP",.pub⟩]]]),cls (.pub "NoRelayState".toUTF8)] = [cls (τ ⟨"SP",.pub⟩),cls (τ ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [τ ⟨"id_authnrequest",.fresh⟩, .app "pair" [τ ⟨"SP",.pub⟩, τ ⟨"IdP",.pub⟩]]]),cls (.pub "NoRelayState".toUTF8)] at xEq
  simp only [List.cons.injEq,and_true] at xEq
  have startX := xfire.action R[18].actions[1] (List.getElem_mem ..)
  change tr.actionOccursAt (row "SP_Resource_Request" [cls (x ⟨"SP",.pub⟩),cls (x ⟨"IdP",.pub⟩),cls (x ⟨"id_authnrequest",.fresh⟩),cls (x ⟨"url",.pub⟩)]) _ at startX
  have startA := afire.action R[18].actions[1] (List.getElem_mem ..)
  change tr.actionOccursAt (row "SP_Resource_Request" [cls (a ⟨"SP",.pub⟩),cls (a ⟨"IdP",.pub⟩),cls (a ⟨"id_authnrequest",.fresh⟩),cls (a ⟨"url",.pub⟩)]) _ at startA
  have xreq : cls (x ⟨"id_authnrequest",.fresh⟩) = cls (τ ⟨"id_authnrequest",.fresh⟩) := subEq xEq.2.2 [1,0] rfl rfl
  rw [xEq.1,sp] at startX
  rw [asp] at startA
  have whenEq := spRequestTime adm ⟨σ ⟨"SP",.pub⟩,T.built_term (by intro h; contradiction) σfire.sorted (.var ⟨"SP",.pub⟩) (by decide +kernel)⟩ startX startA
  have both := Theory.sameTimeAction adm.1 "SP_Resource_Request" (by decide +kernel) rfl rfl (whenEq ▸ startX) startA
  have req : cls (x ⟨"id_authnrequest",.fresh⟩) = cls (a ⟨"id_authnrequest",.fresh⟩) := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) both)
  have event := τfire.action R[19].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "SP_Resource_Request_With_Artifact" [cls (τ ⟨"SP",.pub⟩),cls (τ ⟨"IdP",.pub⟩),cls (τ ⟨"id_authnrequest",.fresh⟩),cls (τ ⟨"messageHandle",.fresh⟩)]) _ at event
  rw [sp,idp,← xreq,req,aid,handle] at event
  exact ⟨u,event⟩

private theorem idpInit (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {a : GFact FV PV E} {t : Rat}
    (seen : tr.actionOccursAt a t) {idp : Q} (key : (⟨"IdP_Params",false,some [0]⟩ : Projection).key a = some [idp]) :
    ∃ u, tr.actionOccursAt (row "Initialize_IdP" [idp]) u := by
  obtain ⟨u,x,_,⟨init,same⟩,_⟩ := priorArguments T ⟨"Initialize_IdP",false,some [0]⟩ ⟨"IdP_Params",false,some [0]⟩
    [⟨"IdP_Initialized",true,some [0]⟩,⟨"IdP_State_1",false,some [0]⟩,⟨"IdP_State_2",false,some [0]⟩]
    1 (by decide +kernel) (by decide +kernel) (by intro h; contradiction) valid seen key
  change some [cls (x 0)] = some [idp] at same
  change tr.actionOccursAt (row "Initialize_IdP" [cls (x 0)]) u at init
  exact ⟨u,(Option.some.inj same) ▸ init⟩

theorem finishTime (adm : T.IsAdmissibleTrace tr) (idp idp' : Value T.sig)
    {t u : Rat} {xs ys : List Q}
    (one : tr.actionOccursAt (row "IdP_Params" (cls idp.term :: xs)) t)
    (two : tr.actionOccursAt (row "IdP_Params" (cls idp'.term :: ys)) u) : t = u := by
  obtain ⟨v,a⟩ := idpInit adm.1 one (idp := cls idp.term) rfl
  obtain ⟨w,b⟩ := idpInit adm.1 two (idp := cls idp'.term) rfl
  let names : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨names.subst,fun _ => 0⟩
  have law := adm.2 SAML_signed_norelaystate_weakid_Executables.One_IdP.deep
    (List.getElem_mem (l := T.restrictions) (n := 4) (by decide)) θ names.sorted
    idp.term idp.built idp'.term idp'.built v w ⟨a,b⟩
  have same := Msg.cls_eq_iff.mpr law.1
  change cls idp.term = cls idp'.term at same
  rw [← same] at two
  apply IndexedBudget.uniqueFromAction (T := T) [("IdP_State_1",0),("IdP_State_2",0)] [("IdP_Params",0)] "Start_IdP"
    (by decide +kernel) (by decide +kernel) adm.1 (cls idp.term) _ rfl rfl one two
  intro i j first second
  exact adm.2 SAML_signed_norelaystate_weakid_Executables.One_IdP_Session.deep
    (List.getElem_mem (l := T.restrictions) (n := 7) (by decide)) θ names.sorted idp.term idp.built i j ⟨first,second⟩

end SAML_signed_norelaystate_weakid.IdpAgreement
