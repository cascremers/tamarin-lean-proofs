import External.saml_sso.Shared.Agreement
import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.helper_Either_Honest_or_Compromised_SP

namespace SAML_signed_norelaystate_weakid.Resolution
open Tamarin.Semantics GroundExecution Envelope TLS Agreement

variable {tr : Trace FV PV E}

private theorem consumesResolve {σ : GSubst FV PV} {g : GroundRuleInstance FV PV E}
    (inst : IsGroundInstance T.sig (T.protocolAndDeductionRules ++ [freshRule]) g)
    (act : (R[19].actions[1].inst E σ) ∈ g.actions) :
    (row "New_Id" [cls (σ ⟨"id_artifactresolve",.fresh⟩)]) ∈ g.premises := by
  obtain ⟨ep,he,τ,rfl,same⟩ := T.emitter_of_instance inst act
  change ep ∈ [(R[19],R[19].actions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have signed := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) same)
  have idEq := subEq signed [1,0] (x := τ ⟨"id_artifactresolve",.fresh⟩) (y := σ ⟨"id_artifactresolve",.fresh⟩) rfl rfl
  rw [← idEq]
  exact List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[19].premises) (n := 3) (by decide))

private theorem handleOfResolve (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {t u σ τ} (first : FiringAt T tr t R[19] σ) (second : FiringAt T tr u R[19] τ)
    (sameId : cls (τ ⟨"id_artifactresolve",.fresh⟩) = cls (σ ⟨"id_artifactresolve",.fresh⟩)) : cls (τ ⟨"messageHandle",.fresh⟩) = cls (σ ⟨"messageHandle",.fresh⟩) := by
  have atFirst := first.action R[19].actions[1] (List.getElem_mem ..)
  have atSecond := second.action R[19].actions[1] (List.getElem_mem ..)
  have times := Theory.time_of_registered_token valid "New_Id" "Generate_New_Id" [cls (σ ⟨"id_artifactresolve",.fresh⟩)]
    (by decide +kernel) (by decide +kernel) (fun u v a b => Theory.fresh_action_time valid (by decide +kernel) 0 0
      (by change (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "Generate_New_Id" 0) = true; decide +kernel)
      (by change (T.protocolAndDeductionRules ++ [freshRule]).all (·.freshArgument "Generate_New_Id" 0) = true; decide +kernel) rfl rfl a b)
    (fun _ inst act => consumesResolve inst act)
    (fun _ inst act => sameId ▸ consumesResolve inst act) atFirst atSecond
  subst u
  have event := Theory.sameTimeAction valid "SP_Resource_Request_With_Artifact" (by decide +kernel) rfl rfl
    (second.action R[19].actions[0] (List.getElem_mem ..)) (first.action R[19].actions[0] (List.getElem_mem ..))
  exact Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[3]?) event)

theorem handleFromRequest (adm : SamlClientSP.commonTheory.IsAdmissibleTrace tr) {t u σ w}
    (σfire : FiringAt T tr t R[23] σ) (wfire : FiringAt T tr u R[19] w)
    (session : cls (σ ⟨"client_ID_TLS_SP_IdP",.fresh⟩) = cls (w ⟨"client_ID_TLS_SP_IdP",.fresh⟩))
    (resolve : cls (σ ⟨"id_artifactresolve",.fresh⟩) = cls (w ⟨"id_artifactresolve",.fresh⟩)) :
    cls (σ ⟨"messageHandle",.fresh⟩) = cls (w ⟨"messageHandle",.fresh⟩) := by
  obtain ⟨ep,he,τ,u,lt,τfire,emitted⟩ := requestOrigin σfire R[23].premises[5] (List.getElem_mem ..) [σ ⟨"IdP",.pub⟩, σ ⟨"client_ID_TLS_SP_IdP",.fresh⟩, .app "pair" [.app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [σ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]]]], .app "sign" [.app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [σ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]]]], σ ⟨"ltkSP",.fresh⟩]]] rfl
  change ep ∈ [(R[13],R[13].conclusions[0].args[0]), (R[19],R[19].conclusions[1].args[0]), (R[24],R[24].conclusions[1].args[0]), (R[25],R[25].conclusions[1].args[0]), (R[26],R[26].conclusions[1].args[0]), (R[27],R[27].conclusions[1].args[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · have tls := subEq emitted [1] (x := τ ⟨"tls_session_id",.fresh⟩) (y := σ ⟨"client_ID_TLS_SP_IdP",.fresh⟩) rfl rfl
    have cl := client τfire R[13].premises[1] (List.getElem_mem ..) rfl rfl
    have src := client wfire R[19].premises[6] (List.getElem_mem ..) rfl rfl
    change Start (tr := tr) (cls (τ ⟨"Agent",.pub⟩)) _ (cls (τ ⟨"tls_session_id",.fresh⟩)) at cl
    rw [tls,session] at cl
    have agent := (endpoints adm.1 cl src).1
    obtain ⟨j,corrupt⟩ := compromised τfire R[13].premises[2] (List.getElem_mem ..) rfl rfl
    change tr.actionOccursAt (row "Compromise_Agent" [cls (τ ⟨"Agent",.pub⟩)]) j at corrupt
    rw [agent] at corrupt
    obtain ⟨ep,he,x,xTime,xLt,xfire,xEq⟩ := wfire.origin R[19].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[18],R[18].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    replace xEq := congrArg (fun f : GFact FV PV E => f.args) xEq
    change [cls (x ⟨"SP",.pub⟩),cls (x ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [x ⟨"id_authnrequest",.fresh⟩, .app "pair" [x ⟨"SP",.pub⟩, x ⟨"IdP",.pub⟩]]]),cls (.pub "NoRelayState".toUTF8)] = [cls (w ⟨"SP",.pub⟩),cls (w ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [w ⟨"id_authnrequest",.fresh⟩, .app "pair" [w ⟨"SP",.pub⟩, w ⟨"IdP",.pub⟩]]]),cls (.pub "NoRelayState".toUTF8)] at xEq
    simp only [List.cons.injEq,and_true] at xEq
    obtain ⟨ep,he,y,yTime,yLt,yfire,yEq⟩ := xfire.origin R[18].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[2],R[2].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    replace yEq := congrArg (fun f : GFact FV PV E => f.args) yEq
    change [cls (y ⟨"SP",.pub⟩)] = [cls (x ⟨"SP",.pub⟩)] at yEq
    simp only [List.cons.injEq,and_true] at yEq
    have init := yfire.action R[2].actions[0] (List.getElem_mem ..)
    change tr.actionOccursAt (row "Initialize_SP" [cls (y ⟨"SP",.pub⟩)]) _ at init
    rw [yEq,xEq.1] at init
    let b : GroundBindings T.sig := {}
    let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
    exact False.elim (SAML_signed_norelaystate_weakid_ClientSP.helper_Either_Honest_or_Compromised_SP.proof tr adm θ b.sorted (w ⟨"SP",.pub⟩) (T.built_term (by intro h; contradiction) wfire.sorted (.var ⟨"SP",.pub⟩) (by decide +kernel)) j yTime ⟨corrupt,init⟩)
  · have idEq := subEq emitted [2, 0, 1, 0] (x := τ ⟨"id_artifactresolve",.fresh⟩) (y := σ ⟨"id_artifactresolve",.fresh⟩) rfl rfl
    have handle := subEq emitted [2, 0, 1, 1, 1, 1, 1] (x := τ ⟨"messageHandle",.fresh⟩) (y := σ ⟨"messageHandle",.fresh⟩) rfl rfl
    exact handle.symm.trans (handleOfResolve adm.1 wfire τfire (idEq.trans resolve))
  · have field := subEq emitted [2, 0] (x := .pub "ResourceRequest".toUTF8) (y := .app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [σ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]]]]) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.pub "ResourceRequest".toUTF8) = signingAlgebra.eval (.app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [σ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]]]]) at bad
    cases bad
  · have field := subEq emitted [2, 0] (x := τ ⟨"IdP",.pub⟩) (y := .app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [σ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]]]]) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (τ ⟨"IdP",.pub⟩) = signingAlgebra.eval (.app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [σ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]]]]) at bad
    obtain ⟨valX,eqX⟩ := τfire.sorted (⟨"IdP",.pub⟩ : Var)
    change τ ⟨"IdP",.pub⟩ = .pub valX at eqX
    rw [eqX] at bad
    cases bad
  · have field := subEq emitted [2, 0] (x := .pub "IAuthAndConsent".toUTF8) (y := .app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [σ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]]]]) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.pub "IAuthAndConsent".toUTF8) = signingAlgebra.eval (.app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [σ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]]]]) at bad
    cases bad
  · have field := subEq emitted [2, 0, 0] (x := .pub "Artifact".toUTF8) (y := .pub "ArtifactResolve".toUTF8) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.pub "Artifact".toUTF8) = signingAlgebra.eval (.pub "ArtifactResolve".toUTF8) at bad
    exact False.elim ((by decide : "Artifact".toUTF8 ≠ "ArtifactResolve".toUTF8) (Term.pub.inj bad))

end SAML_signed_norelaystate_weakid.Resolution
