import External.saml_sso.Shared.TLS
import TamarinDyLean.ProtocolProofs.ActionArguments

namespace SAML_signed_norelaystate_weakid.Agreement
open Tamarin.Semantics GroundExecution Envelope TLS

variable {tr : Trace FV PV E}

theorem artifactResponse (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {t σ} (σfire : FiringAt T tr t R[20] σ) :
    Comp (tr := tr) (cls (σ ⟨"IdP",.pub⟩)) ∨
    ∃ τ u, u < t ∧ FiringAt T tr u R[23] τ ∧
      cls (τ ⟨"IdP",.pub⟩) = cls (σ ⟨"IdP",.pub⟩) ∧
      cls (τ ⟨"SP",.pub⟩) = cls (σ ⟨"SP",.pub⟩) ∧
      cls (τ ⟨"clientID",.fresh⟩) = cls (σ ⟨"clientID",.fresh⟩) ∧
      cls (τ ⟨"id_authnrequest",.fresh⟩) = cls (σ ⟨"id_authnrequest",.fresh⟩) ∧
      cls (τ ⟨"id_artifactresolve",.fresh⟩) = cls (σ ⟨"id_artifactresolve",.fresh⟩) ∧
      cls (τ ⟨"client_ID_TLS_SP_IdP",.fresh⟩) = cls (σ ⟨"client_ID_TLS_SP_IdP",.fresh⟩) ∧
      cls (τ ⟨"assertion_secret",.fresh⟩) = cls (σ ⟨"assertion_secret",.fresh⟩) := by
  obtain ⟨ep,he,τ,u,lt,τfire,emitted⟩ := responseOrigin σfire R[20].premises[4] (List.getElem_mem ..) [σ ⟨"client_ID_TLS_SP_IdP",.fresh⟩, .app "pair" [.app "pair" [.pub "ArtifactResponse".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [σ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [.app "pair" [.pub "Response".toUTF8, .app "pair" [σ ⟨"id_response",.fresh⟩, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [.pub "Assertion".toUTF8, .app "pair" [σ ⟨"id_assertion",.fresh⟩, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [.app "pair" [.pub "Subject".toUTF8, .app "pair" [σ ⟨"clientID",.fresh⟩, σ ⟨"id_authnrequest",.fresh⟩]], .app "pair" [.app "pair" [.pub "Audience".toUTF8, σ ⟨"SP",.pub⟩], σ ⟨"assertion_secret",.fresh⟩]]]]]]]]], σ ⟨"ResponseSignature",.msg⟩]]]], .app "sign" [.app "pair" [.pub "ArtifactResponse".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [σ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [.app "pair" [.pub "Response".toUTF8, .app "pair" [σ ⟨"id_response",.fresh⟩, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [.pub "Assertion".toUTF8, .app "pair" [σ ⟨"id_assertion",.fresh⟩, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [.app "pair" [.pub "Subject".toUTF8, .app "pair" [σ ⟨"clientID",.fresh⟩, σ ⟨"id_authnrequest",.fresh⟩]], .app "pair" [.app "pair" [.pub "Audience".toUTF8, σ ⟨"SP",.pub⟩], σ ⟨"assertion_secret",.fresh⟩]]]]]]]]], σ ⟨"ResponseSignature",.msg⟩]]]], σ ⟨"ltkIdP",.fresh⟩]]] rfl
  change ep ∈ [(R[16],R[16].conclusions[0].args[0]), (R[18],R[18].conclusions[1].args[0]), (R[20],R[20].conclusions[0].args[0]), (R[21],R[21].conclusions[1].args[0]), (R[22],R[22].conclusions[1].args[0]), (R[23],R[23].conclusions[0].args[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · have session := subEq emitted [0] (x := τ ⟨"tls_session_id",.fresh⟩) (y := σ ⟨"client_ID_TLS_SP_IdP",.fresh⟩) rfl rfl
    obtain ⟨ep,he,w,wTime,wLt,wfire,wEq⟩ := σfire.origin R[20].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[19],R[19].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    replace wEq := congrArg (fun f : GFact FV PV E => f.args) wEq
    change [cls (w ⟨"SP",.pub⟩),cls (w ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [w ⟨"id_authnrequest",.fresh⟩, .app "pair" [w ⟨"SP",.pub⟩, w ⟨"IdP",.pub⟩]]]),cls (w ⟨"url",.pub⟩),cls (.app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [w ⟨"id_artifactresolve",.fresh⟩, .app "pair" [w ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [w ⟨"IdP",.pub⟩, w ⟨"messageHandle",.fresh⟩]]]]]),cls (w ⟨"client_ID_TLS_C_SP",.fresh⟩),cls (w ⟨"client_ID_TLS_SP_IdP",.fresh⟩)] = [cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, σ ⟨"IdP",.pub⟩]]]),cls (σ ⟨"url",.pub⟩),cls (.app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [σ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]]]]),cls (σ ⟨"client_ID_TLS_C_SP",.fresh⟩),cls (σ ⟨"client_ID_TLS_SP_IdP",.fresh⟩)] at wEq
    simp only [List.cons.injEq,and_true] at wEq
    have cl := client wfire R[19].premises[6] (List.getElem_mem ..) rfl rfl
    obtain ⟨_,sv⟩ := server τfire R[16].premises[2] (List.getElem_mem ..) rfl rfl
    have corruptS := compromised τfire R[16].premises[1] (List.getElem_mem ..) rfl rfl
    change Start (tr := tr) _ (cls (τ ⟨"Agent",.pub⟩)) (cls (τ ⟨"tls_session_id",.fresh⟩)) at sv
    change Start (tr := tr) _ (cls (w ⟨"IdP",.pub⟩)) (cls (w ⟨"client_ID_TLS_SP_IdP",.fresh⟩)) at cl
    rw [wEq.2.2.2.2.2.2] at cl
    rw [session] at sv
    have serverEq := (endpoints valid cl sv).2
    change Comp (tr := tr) (cls (τ ⟨"Agent",.pub⟩)) at corruptS
    exact Or.inl (wEq.2.1 ▸ (serverEq.symm ▸ corruptS))
  · have field := subEq emitted [1, 0] (x := τ ⟨"IdP",.pub⟩) (y := .app "pair" [.pub "ArtifactResponse".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [σ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [.app "pair" [.pub "Response".toUTF8, .app "pair" [σ ⟨"id_response",.fresh⟩, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [.pub "Assertion".toUTF8, .app "pair" [σ ⟨"id_assertion",.fresh⟩, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [.app "pair" [.pub "Subject".toUTF8, .app "pair" [σ ⟨"clientID",.fresh⟩, σ ⟨"id_authnrequest",.fresh⟩]], .app "pair" [.app "pair" [.pub "Audience".toUTF8, σ ⟨"SP",.pub⟩], σ ⟨"assertion_secret",.fresh⟩]]]]]]]]], σ ⟨"ResponseSignature",.msg⟩]]]]) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (τ ⟨"IdP",.pub⟩) = signingAlgebra.eval (.app "pair" [.pub "ArtifactResponse".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [σ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [.app "pair" [.pub "Response".toUTF8, .app "pair" [σ ⟨"id_response",.fresh⟩, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [.pub "Assertion".toUTF8, .app "pair" [σ ⟨"id_assertion",.fresh⟩, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [.app "pair" [.pub "Subject".toUTF8, .app "pair" [σ ⟨"clientID",.fresh⟩, σ ⟨"id_authnrequest",.fresh⟩]], .app "pair" [.app "pair" [.pub "Audience".toUTF8, σ ⟨"SP",.pub⟩], σ ⟨"assertion_secret",.fresh⟩]]]]]]]]], σ ⟨"ResponseSignature",.msg⟩]]]]) at bad
    obtain ⟨valX,eqX⟩ := τfire.sorted (⟨"IdP",.pub⟩ : Var)
    change τ ⟨"IdP",.pub⟩ = .pub valX at eqX
    rw [eqX] at bad
    cases bad
  · have field := subEq emitted [1, 0] (x := τ ⟨"res",.fresh⟩) (y := .app "pair" [.pub "ArtifactResponse".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [σ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [.app "pair" [.pub "Response".toUTF8, .app "pair" [σ ⟨"id_response",.fresh⟩, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [.pub "Assertion".toUTF8, .app "pair" [σ ⟨"id_assertion",.fresh⟩, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [.app "pair" [.pub "Subject".toUTF8, .app "pair" [σ ⟨"clientID",.fresh⟩, σ ⟨"id_authnrequest",.fresh⟩]], .app "pair" [.app "pair" [.pub "Audience".toUTF8, σ ⟨"SP",.pub⟩], σ ⟨"assertion_secret",.fresh⟩]]]]]]]]], σ ⟨"ResponseSignature",.msg⟩]]]]) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (τ ⟨"res",.fresh⟩) = signingAlgebra.eval (.app "pair" [.pub "ArtifactResponse".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [σ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [.app "pair" [.pub "Response".toUTF8, .app "pair" [σ ⟨"id_response",.fresh⟩, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [.pub "Assertion".toUTF8, .app "pair" [σ ⟨"id_assertion",.fresh⟩, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [.app "pair" [.pub "Subject".toUTF8, .app "pair" [σ ⟨"clientID",.fresh⟩, σ ⟨"id_authnrequest",.fresh⟩]], .app "pair" [.app "pair" [.pub "Audience".toUTF8, σ ⟨"SP",.pub⟩], σ ⟨"assertion_secret",.fresh⟩]]]]]]]]], σ ⟨"ResponseSignature",.msg⟩]]]]) at bad
    obtain ⟨valX,eqX⟩ := τfire.sorted (⟨"res",.fresh⟩ : Var)
    change τ ⟨"res",.fresh⟩ = .fresh valX at eqX
    rw [eqX] at bad
    cases bad
  · have field := subEq emitted [1, 0] (x := .pub "PlsAuthAndConsent".toUTF8) (y := .app "pair" [.pub "ArtifactResponse".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [σ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [.app "pair" [.pub "Response".toUTF8, .app "pair" [σ ⟨"id_response",.fresh⟩, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [.pub "Assertion".toUTF8, .app "pair" [σ ⟨"id_assertion",.fresh⟩, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [.app "pair" [.pub "Subject".toUTF8, .app "pair" [σ ⟨"clientID",.fresh⟩, σ ⟨"id_authnrequest",.fresh⟩]], .app "pair" [.app "pair" [.pub "Audience".toUTF8, σ ⟨"SP",.pub⟩], σ ⟨"assertion_secret",.fresh⟩]]]]]]]]], σ ⟨"ResponseSignature",.msg⟩]]]]) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.pub "PlsAuthAndConsent".toUTF8) = signingAlgebra.eval (.app "pair" [.pub "ArtifactResponse".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [σ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [.app "pair" [.pub "Response".toUTF8, .app "pair" [σ ⟨"id_response",.fresh⟩, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [.pub "Assertion".toUTF8, .app "pair" [σ ⟨"id_assertion",.fresh⟩, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [.app "pair" [.pub "Subject".toUTF8, .app "pair" [σ ⟨"clientID",.fresh⟩, σ ⟨"id_authnrequest",.fresh⟩]], .app "pair" [.app "pair" [.pub "Audience".toUTF8, σ ⟨"SP",.pub⟩], σ ⟨"assertion_secret",.fresh⟩]]]]]]]]], σ ⟨"ResponseSignature",.msg⟩]]]]) at bad
    cases bad
  · have field := subEq emitted [1, 0, 0] (x := .pub "Artifact".toUTF8) (y := .pub "ArtifactResponse".toUTF8) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.pub "Artifact".toUTF8) = signingAlgebra.eval (.pub "ArtifactResponse".toUTF8) at bad
    exact False.elim ((by decide : "Artifact".toUTF8 ≠ "ArtifactResponse".toUTF8) (Term.pub.inj bad))
  · right
    refine ⟨τ,u,lt,τfire,?_,?_,?_,?_,?_,?_,?_⟩
    · exact subEq emitted [1, 0, 1, 0] rfl rfl
    · exact subEq emitted [1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1] rfl rfl
    · exact subEq emitted [1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0] rfl rfl
    · exact subEq emitted [1, 0, 1, 1, 1, 0, 1, 1, 1, 0] rfl rfl
    · exact subEq emitted [1, 0, 1, 1, 0] rfl rfl
    · exact subEq emitted [0] rfl rfl
    · exact subEq emitted [1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1] rfl rfl

end SAML_signed_norelaystate_weakid.Agreement
