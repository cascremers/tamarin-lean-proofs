import External.saml_sso.Shared.Identity

namespace SAML_signed_norelaystate_weakid.Consent
open Tamarin.Semantics GroundExecution Envelope TLS Identity Resource
variable {tr : Trace FV PV E}

theorem consentEvidence (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {t σ} (σfire : FiringAt T tr t R[22] σ)
    {clientAgent peer : Q} (start : Start (tr := tr) clientAgent peer (cls (σ ⟨"client_ID_TLS_C_IdP",.fresh⟩)))
    (honest : ¬ Comp (tr := tr) clientAgent) :
    Assigned tr clientAgent (cls (σ ⟨"clientID",.fresh⟩)) ∧
    ∃ τ u, FiringAt T tr u R[26] τ ∧
      cls (τ ⟨"tls_session_id_C_IdP_1",.fresh⟩) = cls (σ ⟨"client_ID_TLS_C_IdP",.fresh⟩) ∧
      cls (τ ⟨"auth_session",.fresh⟩) = cls (σ ⟨"auth_session",.fresh⟩) := by
  obtain ⟨ep,he,τ,u,lt,τfire,emitted⟩ := requestOrigin σfire R[22].premises[4] (List.getElem_mem ..) [σ ⟨"IdP",.pub⟩, σ ⟨"client_ID_TLS_C_IdP",.fresh⟩, .app "pair" [.pub "IAuthAndConsent".toUTF8, .app "pair" [σ ⟨"clientID",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [σ ⟨"clientSecret",.fresh⟩, σ ⟨"auth_session",.fresh⟩]]]]]] rfl
  change ep ∈ [(R[13],R[13].conclusions[0].args[0]), (R[19],R[19].conclusions[1].args[0]), (R[24],R[24].conclusions[1].args[0]), (R[25],R[25].conclusions[1].args[0]), (R[26],R[26].conclusions[1].args[0]), (R[27],R[27].conclusions[1].args[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · have tls := subEq emitted [1] (x := τ ⟨"tls_session_id",.fresh⟩) (y := σ ⟨"client_ID_TLS_C_IdP",.fresh⟩) rfl rfl
    have sender := client τfire R[13].premises[1] (List.getElem_mem ..) rfl rfl
    change Start (tr := tr) (cls (τ ⟨"Agent",.pub⟩)) _ (cls (τ ⟨"tls_session_id",.fresh⟩)) at sender
    rw [tls] at sender
    have agent := (endpoints valid sender start).1
    have corrupt := compromised τfire R[13].premises[2] (List.getElem_mem ..) rfl rfl
    change Comp (tr := tr) (cls (τ ⟨"Agent",.pub⟩)) at corrupt
    rw [agent] at corrupt
    exact False.elim (honest corrupt)
  · have field := subEq emitted [2, 0] (x := .app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [τ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [τ ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [τ ⟨"IdP",.pub⟩, τ ⟨"messageHandle",.fresh⟩]]]]]) (y := .pub "IAuthAndConsent".toUTF8) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [τ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [τ ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [τ ⟨"IdP",.pub⟩, τ ⟨"messageHandle",.fresh⟩]]]]]) = signingAlgebra.eval (.pub "IAuthAndConsent".toUTF8) at bad
    cases bad
  · have field := subEq emitted [2, 0] (x := .pub "ResourceRequest".toUTF8) (y := .pub "IAuthAndConsent".toUTF8) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.pub "ResourceRequest".toUTF8) = signingAlgebra.eval (.pub "IAuthAndConsent".toUTF8) at bad
    exact False.elim ((by decide : "ResourceRequest".toUTF8 ≠ "IAuthAndConsent".toUTF8) (Term.pub.inj bad))
  · have field := subEq emitted [2, 1, 0] (x := τ ⟨"url",.pub⟩) (y := σ ⟨"clientID",.fresh⟩) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (τ ⟨"url",.pub⟩) = signingAlgebra.eval (σ ⟨"clientID",.fresh⟩) at bad
    obtain ⟨valX,eqX⟩ := τfire.sorted (⟨"url",.pub⟩ : Var)
    change τ ⟨"url",.pub⟩ = .pub valX at eqX
    rw [eqX] at bad
    obtain ⟨valY,eqY⟩ := σfire.sorted (⟨"clientID",.fresh⟩ : Var)
    change σ ⟨"clientID",.fresh⟩ = .fresh valY at eqY
    rw [eqY] at bad
    cases bad
  · have tls := subEq emitted [1] (x := τ ⟨"tls_session_id_C_IdP_1",.fresh⟩) (y := σ ⟨"client_ID_TLS_C_IdP",.fresh⟩) rfl rfl
    have sender := client τfire R[26].premises[4] (List.getElem_mem ..) rfl rfl
    change Start (tr := tr) (cls (τ ⟨"C",.pub⟩)) _ (cls (τ ⟨"tls_session_id_C_IdP_1",.fresh⟩)) at sender
    rw [tls] at sender
    have agent := (endpoints valid sender start).1
    have idEq : cls (τ ⟨"clientID",.fresh⟩) = cls (σ ⟨"clientID",.fresh⟩) := subEq emitted [2,1,0] rfl rfl
    have reg := assigned τfire R[26].premises[1] (List.getElem_mem ..) rfl rfl
    change Assigned tr (cls (τ ⟨"C",.pub⟩)) (cls (τ ⟨"clientID",.fresh⟩)) at reg
    rw [agent,idEq] at reg
    exact ⟨reg,τ,u,τfire,tls,subEq emitted [2,1,1,1,1,1] rfl rfl⟩
  · have field := subEq emitted [2, 0] (x := .app "pair" [.pub "Artifact".toUTF8, .app "pair" [τ ⟨"Agent",.pub⟩, τ ⟨"messageHandle",.fresh⟩]]) (y := .pub "IAuthAndConsent".toUTF8) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.app "pair" [.pub "Artifact".toUTF8, .app "pair" [τ ⟨"Agent",.pub⟩, τ ⟨"messageHandle",.fresh⟩]]) = signingAlgebra.eval (.pub "IAuthAndConsent".toUTF8) at bad
    cases bad

theorem consentOwnerOnTrace (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {t σ} (σfire : FiringAt T tr t R[22] σ)
    {clientAgent peer : Q} (start : Start (tr := tr) clientAgent peer (cls (σ ⟨"client_ID_TLS_C_IdP",.fresh⟩)))
    (honest : ¬ Comp (tr := tr) clientAgent) : Assigned tr clientAgent (cls (σ ⟨"clientID",.fresh⟩)) :=
  (consentEvidence valid σfire start honest).1

/-- The browser accepts the identity provider's artifact on the session on
which it sent consent. Its authenticated client ID belongs to that browser. -/
theorem redirectWithHandle (adm : SamlClientSP.commonTheory.IsAdmissibleTrace tr) {t σ} (σfire : FiringAt T tr t R[27] σ) :
    Comp (tr := tr) (cls (σ ⟨"IdP",.pub⟩)) ∨ ∃ τ u, FiringAt T tr u R[22] τ ∧
      cls (τ ⟨"IdP",.pub⟩) = cls (σ ⟨"IdP",.pub⟩) ∧ cls (τ ⟨"IdP",.pub⟩) = cls (σ ⟨"Agent",.pub⟩) ∧
      cls (τ ⟨"messageHandle",.fresh⟩) = cls (σ ⟨"messageHandle",.fresh⟩) ∧
      Assigned tr (cls (σ ⟨"C",.pub⟩)) (cls (τ ⟨"clientID",.fresh⟩)) := by
  obtain ⟨ep,he,w,wTime,wLt,wfire,wEq⟩ := σfire.origin R[27].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[26],R[26].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace wEq := congrArg (fun f : GFact FV PV E => f.args) wEq
  change [cls (w ⟨"C",.pub⟩),cls (w ⟨"SP",.pub⟩),cls (w ⟨"IdP",.pub⟩),cls (w ⟨"client_session_id",.fresh⟩),cls (w ⟨"tls_session_id_C_IdP_1",.fresh⟩)] = [cls (σ ⟨"C",.pub⟩),cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩),cls (σ ⟨"client_session_id",.fresh⟩),cls (σ ⟨"tls_session_id_C_IdP",.fresh⟩)] at wEq
  simp only [List.cons.injEq,and_true] at wEq
  have cl := client wfire R[26].premises[4] (List.getElem_mem ..) rfl rfl
  change Start (tr := tr) (cls (w ⟨"C",.pub⟩)) (cls (w ⟨"IdP",.pub⟩)) (cls (w ⟨"tls_session_id_C_IdP_1",.fresh⟩)) at cl
  rw [wEq.1,wEq.2.2.1,wEq.2.2.2.2] at cl
  obtain ⟨ep,he,τ,u,lt,τfire,emitted⟩ := responseOrigin σfire R[27].premises[1] (List.getElem_mem ..) [σ ⟨"tls_session_id_C_IdP",.fresh⟩, .app "pair" [.app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"Agent",.pub⟩, σ ⟨"messageHandle",.fresh⟩]], σ ⟨"url",.pub⟩]] rfl
  change ep ∈ [(R[16],R[16].conclusions[0].args[0]), (R[18],R[18].conclusions[1].args[0]), (R[20],R[20].conclusions[0].args[0]), (R[21],R[21].conclusions[1].args[0]), (R[22],R[22].conclusions[1].args[0]), (R[23],R[23].conclusions[0].args[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · have tls := subEq emitted [0] (x := τ ⟨"tls_session_id",.fresh⟩) (y := σ ⟨"tls_session_id_C_IdP",.fresh⟩) rfl rfl
    obtain ⟨_,sv⟩ := server τfire R[16].premises[2] (List.getElem_mem ..) rfl rfl
    change Start (tr := tr) _ (cls (τ ⟨"Agent",.pub⟩)) (cls (τ ⟨"tls_session_id",.fresh⟩)) at sv
    rw [tls] at sv
    have agent := (endpoints adm.1 sv cl).2
    have bad := compromised τfire R[16].premises[1] (List.getElem_mem ..) rfl rfl
    change Comp (tr := tr) (cls (τ ⟨"Agent",.pub⟩)) at bad
    exact Or.inl (agent ▸ bad)
  · have field := subEq emitted [1, 0] (x := τ ⟨"IdP",.pub⟩) (y := .app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"Agent",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (τ ⟨"IdP",.pub⟩) = signingAlgebra.eval (.app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"Agent",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]) at bad
    obtain ⟨valX,eqX⟩ := τfire.sorted (⟨"IdP",.pub⟩ : Var)
    change τ ⟨"IdP",.pub⟩ = .pub valX at eqX
    rw [eqX] at bad
    cases bad
  · have field := subEq emitted [1, 0] (x := τ ⟨"res",.fresh⟩) (y := .app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"Agent",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (τ ⟨"res",.fresh⟩) = signingAlgebra.eval (.app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"Agent",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]) at bad
    obtain ⟨valX,eqX⟩ := τfire.sorted (⟨"res",.fresh⟩ : Var)
    change τ ⟨"res",.fresh⟩ = .fresh valX at eqX
    rw [eqX] at bad
    cases bad
  · have field := subEq emitted [1, 0] (x := .pub "PlsAuthAndConsent".toUTF8) (y := .app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"Agent",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.pub "PlsAuthAndConsent".toUTF8) = signingAlgebra.eval (.app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"Agent",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]) at bad
    cases bad
  · have tls := subEq emitted [0] (x := τ ⟨"client_ID_TLS_C_IdP",.fresh⟩) (y := σ ⟨"tls_session_id_C_IdP",.fresh⟩) rfl rfl
    obtain ⟨_,sv⟩ := server τfire R[22].premises[3] (List.getElem_mem ..) rfl rfl
    change Start (tr := tr) _ (cls (τ ⟨"IdP",.pub⟩)) (cls (τ ⟨"client_ID_TLS_C_IdP",.fresh⟩)) at sv
    rw [tls] at sv
    have agent := (endpoints adm.1 sv cl).2
    have payload : cls (τ ⟨"IdP",.pub⟩) = cls (σ ⟨"Agent",.pub⟩) := subEq emitted [1,0,1,0] rfl rfl
    have owner := consentOwnerOnTrace adm.1 τfire (tls.symm ▸ cl) (redirectHonest adm σfire)
    exact Or.inr ⟨τ,u,τfire,agent,payload,subEq emitted [1,0,1,1] rfl rfl,owner⟩
  · have field := subEq emitted [1, 0, 0] (x := .pub "ArtifactResponse".toUTF8) (y := .pub "Artifact".toUTF8) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.pub "ArtifactResponse".toUTF8) = signingAlgebra.eval (.pub "Artifact".toUTF8) at bad
    exact False.elim ((by decide : "ArtifactResponse".toUTF8 ≠ "Artifact".toUTF8) (Term.pub.inj bad))

theorem consentOwner (adm : T.IsAdmissibleTrace tr) {t σ} (σfire : FiringAt T tr t R[22] σ)
    {clientAgent peer : Q} (start : Start (tr := tr) clientAgent peer (cls (σ ⟨"client_ID_TLS_C_IdP",.fresh⟩)))
    (honest : ¬ Comp (tr := tr) clientAgent) : Assigned tr clientAgent (cls (σ ⟨"clientID",.fresh⟩)) :=
  consentOwnerOnTrace adm.1 σfire start honest

theorem redirectAuthentication (adm : T.IsAdmissibleTrace tr) {t σ} (σfire : FiringAt T tr t R[27] σ) :
    Comp (tr := tr) (cls (σ ⟨"IdP",.pub⟩)) ∨ ∃ τ u, FiringAt T tr u R[22] τ ∧
      cls (τ ⟨"IdP",.pub⟩) = cls (σ ⟨"IdP",.pub⟩) ∧ cls (τ ⟨"IdP",.pub⟩) = cls (σ ⟨"Agent",.pub⟩) ∧
      Assigned tr (cls (σ ⟨"C",.pub⟩)) (cls (τ ⟨"clientID",.fresh⟩)) := by
  rcases redirectWithHandle (SamlClientSP.ofExecutables adm) σfire with bad | ⟨τ,u,fire,idp,agent,_,owner⟩
  · exact Or.inl bad
  · exact Or.inr ⟨τ,u,fire,idp,agent,owner⟩

end SAML_signed_norelaystate_weakid.Consent
