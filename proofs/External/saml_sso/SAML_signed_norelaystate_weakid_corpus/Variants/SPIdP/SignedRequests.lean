import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.SPIdP.SignedOrigin
import External.saml_sso.Shared.Identity
import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.helper_Either_Honest_or_Compromised_SP

namespace SAML_signed_norelaystate_weakid.SignedRequests
open Tamarin.Semantics GroundExecution Envelope TLS SigningKeys
variable {tr : Trace FV PV E}

theorem authentication (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {t σ} (σfire : FiringAt T tr t R[21] σ) (honest : ¬ Comp (tr := tr) (cls (σ ⟨"SP",.pub⟩))) :
    ∃ τ u, u < t ∧ FiringAt T tr u R[18] τ ∧
      cls (τ ⟨"SP",.pub⟩) = cls (σ ⟨"SP",.pub⟩) ∧
      cls (τ ⟨"IdP",.pub⟩) = cls (σ ⟨"IdP",.pub⟩) ∧
      cls (τ ⟨"id_authnrequest",.fresh⟩) = cls (σ ⟨"id_authnrequest",.fresh⟩) := by
  have key := issued σfire R[21].premises[2] (List.getElem_mem ..) rfl rfl
  obtain ⟨τ,u,lt,τfire,eq⟩ := SignedOrigin.origin valid .authentication σfire R[21].premises[5] (List.getElem_mem ..)
    R[21].premises[5].args[0] (List.getElem_mem ..) [2, 1, 1, 1]
    (.app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, σ ⟨"IdP",.pub⟩]]) (σ ⟨"ltkSP",.fresh⟩) key honest rfl
  exact ⟨τ,u,lt,τfire,subEq eq [0, 1, 1, 0] rfl rfl,
    subEq eq [0, 1, 1, 1] rfl rfl,
    subEq eq [0, 1, 0] rfl rfl⟩

theorem resolution (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {t σ} (σfire : FiringAt T tr t R[23] σ) (honest : ¬ Comp (tr := tr) (cls (σ ⟨"SP",.pub⟩))) :
    ∃ τ u, u < t ∧ FiringAt T tr u R[19] τ ∧
      cls (τ ⟨"SP",.pub⟩) = cls (σ ⟨"SP",.pub⟩) ∧
      cls (τ ⟨"IdP",.pub⟩) = cls (σ ⟨"IdP",.pub⟩) ∧
      cls (τ ⟨"id_artifactresolve",.fresh⟩) = cls (σ ⟨"id_artifactresolve",.fresh⟩) ∧
      cls (τ ⟨"messageHandle",.fresh⟩) = cls (σ ⟨"messageHandle",.fresh⟩) := by
  have key := issued σfire R[23].premises[1] (List.getElem_mem ..) rfl rfl
  obtain ⟨τ,u,lt,τfire,eq⟩ := SignedOrigin.origin valid .resolution σfire R[23].premises[5] (List.getElem_mem ..)
    R[23].premises[5].args[0] (List.getElem_mem ..) [2, 1]
    (.app "pair" [σ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]]]) (σ ⟨"ltkSP",.fresh⟩) key honest rfl
  exact ⟨τ,u,lt,τfire,subEq eq [0, 1, 1, 0] rfl rfl,
    subEq eq [0, 1, 1, 1, 1, 0] rfl rfl,
    subEq eq [0, 1, 0] rfl rfl,
    subEq eq [0, 1, 1, 1, 1, 1] rfl rfl⟩

theorem spRequestTime (adm : T.IsAdmissibleTrace tr) (sp : Value T.sig)
    {i₁ i₂ a₁ a₂ u₁ u₂ : Q} {t v : Rat}
    (a : tr.actionOccursAt (row "SP_Resource_Request" [cls sp.term,i₁,a₁,u₁]) t)
    (b : tr.actionOccursAt (row "SP_Resource_Request" [cls sp.term,i₂,a₂,u₂]) v) : t = v := by
  let names : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨names.subst,fun _ => 0⟩
  have one := Theory.coaction_prefix adm.1 "SP_Resource_Request" "Start_SP" 1 (by decide +kernel) a
  have two := Theory.coaction_prefix adm.1 "SP_Resource_Request" "Start_SP" 1 (by decide +kernel) b
  exact adm.2 SAML_signed_norelaystate_weakid_Executables.One_SP_Session.deep
    (List.getElem_mem (l := T.restrictions) (n := 6) (by decide)) θ names.sorted sp.term sp.built t v ⟨one,two⟩

theorem spHonest (adm : SamlClientSP.commonTheory.IsAdmissibleTrace tr) {t σ} (σfire : FiringAt T tr t R[18] σ) :
    ¬ Comp (tr := tr) (cls (σ ⟨"SP",.pub⟩)) := by
  obtain ⟨ep,he,w,wTime,wLt,wfire,wEq⟩ := σfire.origin R[18].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[2],R[2].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace wEq := congrArg (fun f : GFact FV PV E => f.args) wEq
  change [cls (w ⟨"SP",.pub⟩)] = [cls (σ ⟨"SP",.pub⟩)] at wEq
  simp only [List.cons.injEq,and_true] at wEq
  have init := wfire.action R[2].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "Initialize_SP" [cls (w ⟨"SP",.pub⟩)]) _ at init
  rw [wEq] at init
  intro ⟨q,bad⟩
  let names : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨names.subst,fun _ => 0⟩
  exact SAML_signed_norelaystate_weakid_ClientSP.helper_Either_Honest_or_Compromised_SP.proof tr adm θ names.sorted
    (σ ⟨"SP",.pub⟩) (T.built_term (by intro h; contradiction) σfire.sorted (.var ⟨"SP",.pub⟩) (by decide +kernel)) q wTime ⟨bad,init⟩

theorem beforeAuthentication (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {t σ}
    (σfire : FiringAt T tr t R[23] σ) (honest : ¬ Comp (tr := tr) (cls (σ ⟨"SP",.pub⟩))) :
    ∃ τ w u v, FiringAt T tr u R[18] τ ∧ FiringAt T tr v R[22] w ∧ u < v ∧
      cls (τ ⟨"SP",.pub⟩) = cls (σ ⟨"SP",.pub⟩) ∧ cls (τ ⟨"IdP",.pub⟩) = cls (σ ⟨"IdP",.pub⟩) ∧
      cls (τ ⟨"id_authnrequest",.fresh⟩) = cls (σ ⟨"id_authnrequest",.fresh⟩) ∧
      cls (w ⟨"clientID",.fresh⟩) = cls (σ ⟨"clientID",.fresh⟩) ∧ cls (w ⟨"IdP",.pub⟩) = cls (σ ⟨"IdP",.pub⟩) ∧
      cls (w ⟨"SP",.pub⟩) = cls (σ ⟨"SP",.pub⟩) ∧ cls (w ⟨"id_authnrequest",.fresh⟩) = cls (σ ⟨"id_authnrequest",.fresh⟩) := by
  obtain ⟨ep,he,w,wTime,wLt,wfire,wEq⟩ := σfire.origin R[23].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[22],R[22].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace wEq := congrArg (fun f : GFact FV PV E => f.args) wEq
  change [cls (w ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [w ⟨"id_authnrequest",.fresh⟩, .app "pair" [w ⟨"SP",.pub⟩, w ⟨"IdP",.pub⟩]]]),cls (.app "pair" [.pub "Artifact".toUTF8, .app "pair" [w ⟨"IdP",.pub⟩, w ⟨"messageHandle",.fresh⟩]]),cls (w ⟨"clientID",.fresh⟩)] = [cls (σ ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, σ ⟨"IdP",.pub⟩]]]),cls (.app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]),cls (σ ⟨"clientID",.fresh⟩)] at wEq
  simp only [List.cons.injEq,and_true] at wEq
  obtain ⟨ep,he,x,xTime,xLt,xfire,xEq⟩ := wfire.origin R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[21],R[21].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace xEq := congrArg (fun f : GFact FV PV E => f.args) xEq
  change [cls (x ⟨"IdP",.pub⟩),cls (x ⟨"url",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [x ⟨"id_authnrequest",.fresh⟩, .app "pair" [x ⟨"SP",.pub⟩, x ⟨"IdP",.pub⟩]]]),cls (x ⟨"auth_session",.fresh⟩)] = [cls (w ⟨"IdP",.pub⟩),cls (w ⟨"url",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [w ⟨"id_authnrequest",.fresh⟩, .app "pair" [w ⟨"SP",.pub⟩, w ⟨"IdP",.pub⟩]]]),cls (w ⟨"auth_session",.fresh⟩)] at xEq
  simp only [List.cons.injEq,and_true] at xEq
  have xSP : cls (x ⟨"SP",.pub⟩) = cls (w ⟨"SP",.pub⟩) := subEq xEq.2.2.1 [1, 1, 0] rfl rfl
  have xid_authnrequest : cls (x ⟨"id_authnrequest",.fresh⟩) = cls (w ⟨"id_authnrequest",.fresh⟩) := subEq xEq.2.2.1 [1, 0] rfl rfl
  have wSP : cls (w ⟨"SP",.pub⟩) = cls (σ ⟨"SP",.pub⟩) := subEq wEq.2.1 [1, 1, 0] rfl rfl
  have wid_authnrequest : cls (w ⟨"id_authnrequest",.fresh⟩) = cls (σ ⟨"id_authnrequest",.fresh⟩) := subEq wEq.2.1 [1, 0] rfl rfl
  have xhonest : ¬ Comp (tr := tr) (cls (x ⟨"SP",.pub⟩)) := (xSP.trans wSP).symm ▸ honest
  obtain ⟨τ,u,lt,τfire,sp,idp,req⟩ := authentication valid xfire xhonest
  exact ⟨τ,w,u,wTime,τfire,wfire,Std.lt_trans lt xLt,by grind only,by grind only,by grind only,
    wEq.2.2.2,wEq.1,wSP,wid_authnrequest⟩

end SAML_signed_norelaystate_weakid.SignedRequests
