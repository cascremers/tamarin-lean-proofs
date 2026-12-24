import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.ServiceResource

namespace SAML_signed_norelaystate_weakid.ResourceURL
open Tamarin.Semantics GroundExecution Envelope TLS Identity
variable {tr : Trace FV PV E}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem requestAtProvider (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {t σ} (σfire : FiringAt T tr t R[18] σ)
    {client peer} (start : Start (tr := tr) client peer (cls (σ ⟨"tls_session_id_C_SP",.fresh⟩)))
    (honest : ¬ Comp (tr := tr) client) :
    ∃ τ u, FiringAt T tr u R[24] τ ∧
      cls (τ ⟨"tls_session_id_C_SP",.fresh⟩) = cls (σ ⟨"tls_session_id_C_SP",.fresh⟩) ∧
      cls (τ ⟨"url",.pub⟩) = cls (σ ⟨"url",.pub⟩) ∧
      cls (τ ⟨"SP",.pub⟩) = cls (σ ⟨"SP",.pub⟩) := by
  obtain ⟨ep,he,τ,u,lt,τfire,emitted⟩ := requestOrigin σfire R[18].premises[5] (List.getElem_mem ..) [σ ⟨"SP",.pub⟩, σ ⟨"tls_session_id_C_SP",.fresh⟩, .app "pair" [.pub "ResourceRequest".toUTF8, σ ⟨"url",.pub⟩]] rfl
  change ep ∈ [(R[13],R[13].conclusions[0].args[0]), (R[19],R[19].conclusions[1].args[0]), (R[24],R[24].conclusions[1].args[0]), (R[25],R[25].conclusions[1].args[0]), (R[26],R[26].conclusions[1].args[0]), (R[27],R[27].conclusions[1].args[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · have tls := subEq emitted [1] (x := τ ⟨"tls_session_id",.fresh⟩) (y := σ ⟨"tls_session_id_C_SP",.fresh⟩) rfl rfl
    have source := TLS.client τfire R[13].premises[1] (List.getElem_mem ..) rfl rfl
    change Start (tr := tr) (cls (τ ⟨"Agent",.pub⟩)) _ (cls (τ ⟨"tls_session_id",.fresh⟩)) at source
    rw [tls] at source
    have corrupt := compromised τfire R[13].premises[2] (List.getElem_mem ..) rfl rfl
    exact (honest ((endpoints valid source start).1 ▸ corrupt)).elim
  · have field := subEq emitted [2, 0] (x := .app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [τ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [τ ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [τ ⟨"IdP",.pub⟩, τ ⟨"messageHandle",.fresh⟩]]]]]) (y := .pub "ResourceRequest".toUTF8) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [τ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [τ ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [τ ⟨"IdP",.pub⟩, τ ⟨"messageHandle",.fresh⟩]]]]]) = signingAlgebra.eval (.pub "ResourceRequest".toUTF8) at bad
    cases bad
  · exact ⟨τ,u,τfire,subEq emitted [1] rfl rfl,
      subEq emitted [2, 1] rfl rfl,
      subEq emitted [0] rfl rfl⟩
  · have field := subEq emitted [2, 1] (x := .app "pair" [τ ⟨"url",.pub⟩, .app "pair" [.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [τ ⟨"id_authnrequest",.fresh⟩, .app "pair" [τ ⟨"SP1",.pub⟩, τ ⟨"IdP1",.pub⟩]]], .app "sign" [.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [τ ⟨"id_authnrequest",.fresh⟩, .app "pair" [τ ⟨"SP1",.pub⟩, τ ⟨"IdP1",.pub⟩]]], τ ⟨"ltkSP1",.fresh⟩]]]) (y := σ ⟨"url",.pub⟩) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.app "pair" [τ ⟨"url",.pub⟩, .app "pair" [.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [τ ⟨"id_authnrequest",.fresh⟩, .app "pair" [τ ⟨"SP1",.pub⟩, τ ⟨"IdP1",.pub⟩]]], .app "sign" [.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [τ ⟨"id_authnrequest",.fresh⟩, .app "pair" [τ ⟨"SP1",.pub⟩, τ ⟨"IdP1",.pub⟩]]], τ ⟨"ltkSP1",.fresh⟩]]]) = signingAlgebra.eval (σ ⟨"url",.pub⟩) at bad
    obtain ⟨valY,eqY⟩ := σfire.sorted (⟨"url",.pub⟩ : Var)
    change σ ⟨"url",.pub⟩ = .pub valY at eqY
    rw [eqY] at bad
    cases bad
  · have field := subEq emitted [2, 0] (x := .pub "IAuthAndConsent".toUTF8) (y := .pub "ResourceRequest".toUTF8) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.pub "IAuthAndConsent".toUTF8) = signingAlgebra.eval (.pub "ResourceRequest".toUTF8) at bad
    exact False.elim ((by decide : "IAuthAndConsent".toUTF8 ≠ "ResourceRequest".toUTF8) (Term.pub.inj bad))
  · have field := subEq emitted [2, 0] (x := .app "pair" [.pub "Artifact".toUTF8, .app "pair" [τ ⟨"Agent",.pub⟩, τ ⟨"messageHandle",.fresh⟩]]) (y := .pub "ResourceRequest".toUTF8) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.app "pair" [.pub "Artifact".toUTF8, .app "pair" [τ ⟨"Agent",.pub⟩, τ ⟨"messageHandle",.fresh⟩]]) = signingAlgebra.eval (.pub "ResourceRequest".toUTF8) at bad
    cases bad

theorem redirectAtClient (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {t σ} (σfire : FiringAt T tr t R[25] σ)
    {client peer} (start : Start (tr := tr) client peer (cls (σ ⟨"tls_session_id_C_SP",.fresh⟩)))
    (honest : ¬ Comp (tr := tr) peer) :
    ∃ τ u, FiringAt T tr u R[18] τ ∧
      cls (τ ⟨"tls_session_id_C_SP",.fresh⟩) = cls (σ ⟨"tls_session_id_C_SP",.fresh⟩) ∧
      cls (τ ⟨"url",.pub⟩) = cls (σ ⟨"url",.pub⟩) := by
  obtain ⟨ep,he,τ,u,lt,τfire,emitted⟩ := responseOrigin σfire R[25].premises[2] (List.getElem_mem ..) [σ ⟨"tls_session_id_C_SP",.fresh⟩, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [σ ⟨"url",.pub⟩, .app "pair" [.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [σ ⟨"SP1",.pub⟩, σ ⟨"IdP1",.pub⟩]]], .app "sign" [.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [σ ⟨"SP1",.pub⟩, σ ⟨"IdP1",.pub⟩]]], σ ⟨"ltkSP1",.fresh⟩]]]]] rfl
  change ep ∈ [(R[16],R[16].conclusions[0].args[0]), (R[18],R[18].conclusions[1].args[0]), (R[20],R[20].conclusions[0].args[0]), (R[21],R[21].conclusions[1].args[0]), (R[22],R[22].conclusions[1].args[0]), (R[23],R[23].conclusions[0].args[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · have tls := subEq emitted [0] (x := τ ⟨"tls_session_id",.fresh⟩) (y := σ ⟨"tls_session_id_C_SP",.fresh⟩) rfl rfl
    obtain ⟨_,source⟩ := server τfire R[16].premises[2] (List.getElem_mem ..) rfl rfl
    change Start (tr := tr) _ (cls (τ ⟨"Agent",.pub⟩)) (cls (τ ⟨"tls_session_id",.fresh⟩)) at source
    rw [tls] at source
    have corrupt := compromised τfire R[16].premises[1] (List.getElem_mem ..) rfl rfl
    exact (honest ((endpoints valid source start).2 ▸ corrupt)).elim
  · exact ⟨τ,u,τfire,subEq emitted [0] rfl rfl,
      subEq emitted [1, 1, 0] rfl rfl⟩
  · have field := subEq emitted [1, 0] (x := τ ⟨"res",.fresh⟩) (y := σ ⟨"IdP",.pub⟩) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (τ ⟨"res",.fresh⟩) = signingAlgebra.eval (σ ⟨"IdP",.pub⟩) at bad
    obtain ⟨valX,eqX⟩ := τfire.sorted (⟨"res",.fresh⟩ : Var)
    change τ ⟨"res",.fresh⟩ = .fresh valX at eqX
    rw [eqX] at bad
    obtain ⟨valY,eqY⟩ := σfire.sorted (⟨"IdP",.pub⟩ : Var)
    change σ ⟨"IdP",.pub⟩ = .pub valY at eqY
    rw [eqY] at bad
    cases bad
  · have field := subEq emitted [1, 1, 1, 0] (x := τ ⟨"IdP",.pub⟩) (y := .app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [σ ⟨"SP1",.pub⟩, σ ⟨"IdP1",.pub⟩]]]) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (τ ⟨"IdP",.pub⟩) = signingAlgebra.eval (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [σ ⟨"SP1",.pub⟩, σ ⟨"IdP1",.pub⟩]]]) at bad
    obtain ⟨valX,eqX⟩ := τfire.sorted (⟨"IdP",.pub⟩ : Var)
    change τ ⟨"IdP",.pub⟩ = .pub valX at eqX
    rw [eqX] at bad
    cases bad
  · have field := subEq emitted [1, 0] (x := .app "pair" [.pub "Artifact".toUTF8, .app "pair" [τ ⟨"IdP",.pub⟩, τ ⟨"messageHandle",.fresh⟩]]) (y := σ ⟨"IdP",.pub⟩) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.app "pair" [.pub "Artifact".toUTF8, .app "pair" [τ ⟨"IdP",.pub⟩, τ ⟨"messageHandle",.fresh⟩]]) = signingAlgebra.eval (σ ⟨"IdP",.pub⟩) at bad
    obtain ⟨valY,eqY⟩ := σfire.sorted (⟨"IdP",.pub⟩ : Var)
    change σ ⟨"IdP",.pub⟩ = .pub valY at eqY
    rw [eqY] at bad
    cases bad
  · have field := subEq emitted [1, 0] (x := .app "pair" [.pub "ArtifactResponse".toUTF8, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [τ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [.app "pair" [.pub "Response".toUTF8, .app "pair" [τ ⟨"id_response",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [τ ⟨"id_authnrequest",.fresh⟩, .app "pair" [.pub "Assertion".toUTF8, .app "pair" [τ ⟨"id_assertion",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [.app "pair" [.pub "Subject".toUTF8, .app "pair" [τ ⟨"clientID",.fresh⟩, τ ⟨"id_authnrequest",.fresh⟩]], .app "pair" [.app "pair" [.pub "Audience".toUTF8, τ ⟨"SP",.pub⟩], τ ⟨"assertion_secret",.fresh⟩]]]]]]]]], .app "sign" [.app "pair" [.pub "Response".toUTF8, .app "pair" [τ ⟨"id_response",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [τ ⟨"id_authnrequest",.fresh⟩, .app "pair" [.pub "Assertion".toUTF8, .app "pair" [τ ⟨"id_assertion",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [.app "pair" [.pub "Subject".toUTF8, .app "pair" [τ ⟨"clientID",.fresh⟩, τ ⟨"id_authnrequest",.fresh⟩]], .app "pair" [.app "pair" [.pub "Audience".toUTF8, τ ⟨"SP",.pub⟩], τ ⟨"assertion_secret",.fresh⟩]]]]]]]]], τ ⟨"ltkIdP",.fresh⟩]]]]]) (y := σ ⟨"IdP",.pub⟩) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.app "pair" [.pub "ArtifactResponse".toUTF8, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [τ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [.app "pair" [.pub "Response".toUTF8, .app "pair" [τ ⟨"id_response",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [τ ⟨"id_authnrequest",.fresh⟩, .app "pair" [.pub "Assertion".toUTF8, .app "pair" [τ ⟨"id_assertion",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [.app "pair" [.pub "Subject".toUTF8, .app "pair" [τ ⟨"clientID",.fresh⟩, τ ⟨"id_authnrequest",.fresh⟩]], .app "pair" [.app "pair" [.pub "Audience".toUTF8, τ ⟨"SP",.pub⟩], τ ⟨"assertion_secret",.fresh⟩]]]]]]]]], .app "sign" [.app "pair" [.pub "Response".toUTF8, .app "pair" [τ ⟨"id_response",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [τ ⟨"id_authnrequest",.fresh⟩, .app "pair" [.pub "Assertion".toUTF8, .app "pair" [τ ⟨"id_assertion",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [.app "pair" [.pub "Subject".toUTF8, .app "pair" [τ ⟨"clientID",.fresh⟩, τ ⟨"id_authnrequest",.fresh⟩]], .app "pair" [.app "pair" [.pub "Audience".toUTF8, τ ⟨"SP",.pub⟩], τ ⟨"assertion_secret",.fresh⟩]]]]]]]]], τ ⟨"ltkIdP",.fresh⟩]]]]]) = signingAlgebra.eval (σ ⟨"IdP",.pub⟩) at bad
    obtain ⟨valY,eqY⟩ := σfire.sorted (⟨"IdP",.pub⟩ : Var)
    change σ ⟨"IdP",.pub⟩ = .pub valY at eqY
    rw [eqY] at bad
    cases bad

theorem requestAtIdp (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {t σ} (σfire : FiringAt T tr t R[21] σ)
    {client peer} (start : Start (tr := tr) client peer (cls (σ ⟨"tls_session_id_C_IdP",.fresh⟩)))
    (honest : ¬ Comp (tr := tr) client) :
    ∃ τ u, FiringAt T tr u R[25] τ ∧
      cls (τ ⟨"tls_session_id_C_IdP",.fresh⟩) = cls (σ ⟨"tls_session_id_C_IdP",.fresh⟩) ∧
      cls (τ ⟨"url",.pub⟩) = cls (σ ⟨"url",.pub⟩) ∧
      cls (τ ⟨"IdP",.pub⟩) = cls (σ ⟨"IdP",.pub⟩) := by
  obtain ⟨ep,he,τ,u,lt,τfire,emitted⟩ := requestOrigin σfire R[21].premises[5] (List.getElem_mem ..) [σ ⟨"IdP",.pub⟩, σ ⟨"tls_session_id_C_IdP",.fresh⟩, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [σ ⟨"url",.pub⟩, .app "pair" [.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, σ ⟨"IdP",.pub⟩]]], .app "sign" [.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, σ ⟨"IdP",.pub⟩]]], σ ⟨"ltkSP",.fresh⟩]]]]] rfl
  change ep ∈ [(R[13],R[13].conclusions[0].args[0]), (R[19],R[19].conclusions[1].args[0]), (R[24],R[24].conclusions[1].args[0]), (R[25],R[25].conclusions[1].args[0]), (R[26],R[26].conclusions[1].args[0]), (R[27],R[27].conclusions[1].args[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · have tls := subEq emitted [1] (x := τ ⟨"tls_session_id",.fresh⟩) (y := σ ⟨"tls_session_id_C_IdP",.fresh⟩) rfl rfl
    have source := TLS.client τfire R[13].premises[1] (List.getElem_mem ..) rfl rfl
    change Start (tr := tr) (cls (τ ⟨"Agent",.pub⟩)) _ (cls (τ ⟨"tls_session_id",.fresh⟩)) at source
    rw [tls] at source
    have corrupt := compromised τfire R[13].premises[2] (List.getElem_mem ..) rfl rfl
    exact (honest ((endpoints valid source start).1 ▸ corrupt)).elim
  · have field := subEq emitted [2, 0] (x := .app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [τ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [τ ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [τ ⟨"IdP",.pub⟩, τ ⟨"messageHandle",.fresh⟩]]]]]) (y := σ ⟨"IdP",.pub⟩) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [τ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [τ ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [τ ⟨"IdP",.pub⟩, τ ⟨"messageHandle",.fresh⟩]]]]]) = signingAlgebra.eval (σ ⟨"IdP",.pub⟩) at bad
    obtain ⟨valY,eqY⟩ := σfire.sorted (⟨"IdP",.pub⟩ : Var)
    change σ ⟨"IdP",.pub⟩ = .pub valY at eqY
    rw [eqY] at bad
    cases bad
  · have field := subEq emitted [2, 1] (x := τ ⟨"url",.pub⟩) (y := .app "pair" [σ ⟨"url",.pub⟩, .app "pair" [.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, σ ⟨"IdP",.pub⟩]]], .app "sign" [.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, σ ⟨"IdP",.pub⟩]]], σ ⟨"ltkSP",.fresh⟩]]]) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (τ ⟨"url",.pub⟩) = signingAlgebra.eval (.app "pair" [σ ⟨"url",.pub⟩, .app "pair" [.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, σ ⟨"IdP",.pub⟩]]], .app "sign" [.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, σ ⟨"IdP",.pub⟩]]], σ ⟨"ltkSP",.fresh⟩]]]) at bad
    obtain ⟨valX,eqX⟩ := τfire.sorted (⟨"url",.pub⟩ : Var)
    change τ ⟨"url",.pub⟩ = .pub valX at eqX
    rw [eqX] at bad
    cases bad
  · exact ⟨τ,u,τfire,subEq emitted [1] rfl rfl,
      subEq emitted [2, 1, 0] rfl rfl,
      subEq emitted [0] rfl rfl⟩
  · have field := subEq emitted [2, 1, 0] (x := τ ⟨"clientID",.fresh⟩) (y := σ ⟨"url",.pub⟩) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (τ ⟨"clientID",.fresh⟩) = signingAlgebra.eval (σ ⟨"url",.pub⟩) at bad
    obtain ⟨valX,eqX⟩ := τfire.sorted (⟨"clientID",.fresh⟩ : Var)
    change τ ⟨"clientID",.fresh⟩ = .fresh valX at eqX
    rw [eqX] at bad
    obtain ⟨valY,eqY⟩ := σfire.sorted (⟨"url",.pub⟩ : Var)
    change σ ⟨"url",.pub⟩ = .pub valY at eqY
    rw [eqY] at bad
    cases bad
  · have field := subEq emitted [2, 0] (x := .app "pair" [.pub "Artifact".toUTF8, .app "pair" [τ ⟨"Agent",.pub⟩, τ ⟨"messageHandle",.fresh⟩]]) (y := σ ⟨"IdP",.pub⟩) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.app "pair" [.pub "Artifact".toUTF8, .app "pair" [τ ⟨"Agent",.pub⟩, τ ⟨"messageHandle",.fresh⟩]]) = signingAlgebra.eval (σ ⟨"IdP",.pub⟩) at bad
    obtain ⟨valY,eqY⟩ := σfire.sorted (⟨"IdP",.pub⟩ : Var)
    change σ ⟨"IdP",.pub⟩ = .pub valY at eqY
    rw [eqY] at bad
    cases bad

theorem challengeAtClient (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {t σ} (σfire : FiringAt T tr t R[26] σ)
    {client peer} (start : Start (tr := tr) client peer (cls (σ ⟨"tls_session_id_C_IdP",.fresh⟩)))
    (honest : ¬ Comp (tr := tr) peer) :
    ∃ τ u, FiringAt T tr u R[21] τ ∧
      cls (τ ⟨"tls_session_id_C_IdP",.fresh⟩) = cls (σ ⟨"tls_session_id_C_IdP",.fresh⟩) ∧
      cls (τ ⟨"IdP",.pub⟩) = cls (σ ⟨"IdP",.pub⟩) ∧
      cls (τ ⟨"auth_session",.fresh⟩) = cls (σ ⟨"auth_session",.fresh⟩) := by
  obtain ⟨ep,he,τ,u,lt,τfire,emitted⟩ := responseOrigin σfire R[26].premises[3] (List.getElem_mem ..) [σ ⟨"tls_session_id_C_IdP",.fresh⟩, .app "pair" [.pub "PlsAuthAndConsent".toUTF8, .app "pair" [σ ⟨"SP",.pub⟩, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"auth_session",.fresh⟩]]]] rfl
  change ep ∈ [(R[16],R[16].conclusions[0].args[0]), (R[18],R[18].conclusions[1].args[0]), (R[20],R[20].conclusions[0].args[0]), (R[21],R[21].conclusions[1].args[0]), (R[22],R[22].conclusions[1].args[0]), (R[23],R[23].conclusions[0].args[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · have tls := subEq emitted [0] (x := τ ⟨"tls_session_id",.fresh⟩) (y := σ ⟨"tls_session_id_C_IdP",.fresh⟩) rfl rfl
    obtain ⟨_,source⟩ := server τfire R[16].premises[2] (List.getElem_mem ..) rfl rfl
    change Start (tr := tr) _ (cls (τ ⟨"Agent",.pub⟩)) (cls (τ ⟨"tls_session_id",.fresh⟩)) at source
    rw [tls] at source
    have corrupt := compromised τfire R[16].premises[1] (List.getElem_mem ..) rfl rfl
    exact (honest ((endpoints valid source start).2 ▸ corrupt)).elim
  · have field := subEq emitted [1, 1, 1, 0] (x := .app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [τ ⟨"id_authnrequest",.fresh⟩, .app "pair" [τ ⟨"SP",.pub⟩, τ ⟨"IdP",.pub⟩]]]) (y := σ ⟨"IdP",.pub⟩) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [τ ⟨"id_authnrequest",.fresh⟩, .app "pair" [τ ⟨"SP",.pub⟩, τ ⟨"IdP",.pub⟩]]]) = signingAlgebra.eval (σ ⟨"IdP",.pub⟩) at bad
    obtain ⟨valY,eqY⟩ := σfire.sorted (⟨"IdP",.pub⟩ : Var)
    change σ ⟨"IdP",.pub⟩ = .pub valY at eqY
    rw [eqY] at bad
    cases bad
  · have field := subEq emitted [1, 0] (x := τ ⟨"res",.fresh⟩) (y := .pub "PlsAuthAndConsent".toUTF8) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (τ ⟨"res",.fresh⟩) = signingAlgebra.eval (.pub "PlsAuthAndConsent".toUTF8) at bad
    obtain ⟨valX,eqX⟩ := τfire.sorted (⟨"res",.fresh⟩ : Var)
    change τ ⟨"res",.fresh⟩ = .fresh valX at eqX
    rw [eqX] at bad
    cases bad
  · exact ⟨τ,u,τfire,subEq emitted [0] rfl rfl,
      subEq emitted [1, 1, 1, 0] rfl rfl,subEq emitted [1,1,1,1] rfl rfl⟩
  · have field := subEq emitted [1, 0] (x := .app "pair" [.pub "Artifact".toUTF8, .app "pair" [τ ⟨"IdP",.pub⟩, τ ⟨"messageHandle",.fresh⟩]]) (y := .pub "PlsAuthAndConsent".toUTF8) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.app "pair" [.pub "Artifact".toUTF8, .app "pair" [τ ⟨"IdP",.pub⟩, τ ⟨"messageHandle",.fresh⟩]]) = signingAlgebra.eval (.pub "PlsAuthAndConsent".toUTF8) at bad
    cases bad
  · have field := subEq emitted [1, 0] (x := .app "pair" [.pub "ArtifactResponse".toUTF8, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [τ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [.app "pair" [.pub "Response".toUTF8, .app "pair" [τ ⟨"id_response",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [τ ⟨"id_authnrequest",.fresh⟩, .app "pair" [.pub "Assertion".toUTF8, .app "pair" [τ ⟨"id_assertion",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [.app "pair" [.pub "Subject".toUTF8, .app "pair" [τ ⟨"clientID",.fresh⟩, τ ⟨"id_authnrequest",.fresh⟩]], .app "pair" [.app "pair" [.pub "Audience".toUTF8, τ ⟨"SP",.pub⟩], τ ⟨"assertion_secret",.fresh⟩]]]]]]]]], .app "sign" [.app "pair" [.pub "Response".toUTF8, .app "pair" [τ ⟨"id_response",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [τ ⟨"id_authnrequest",.fresh⟩, .app "pair" [.pub "Assertion".toUTF8, .app "pair" [τ ⟨"id_assertion",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [.app "pair" [.pub "Subject".toUTF8, .app "pair" [τ ⟨"clientID",.fresh⟩, τ ⟨"id_authnrequest",.fresh⟩]], .app "pair" [.app "pair" [.pub "Audience".toUTF8, τ ⟨"SP",.pub⟩], τ ⟨"assertion_secret",.fresh⟩]]]]]]]]], τ ⟨"ltkIdP",.fresh⟩]]]]]) (y := .pub "PlsAuthAndConsent".toUTF8) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.app "pair" [.pub "ArtifactResponse".toUTF8, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [τ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [.app "pair" [.pub "Response".toUTF8, .app "pair" [τ ⟨"id_response",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [τ ⟨"id_authnrequest",.fresh⟩, .app "pair" [.pub "Assertion".toUTF8, .app "pair" [τ ⟨"id_assertion",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [.app "pair" [.pub "Subject".toUTF8, .app "pair" [τ ⟨"clientID",.fresh⟩, τ ⟨"id_authnrequest",.fresh⟩]], .app "pair" [.app "pair" [.pub "Audience".toUTF8, τ ⟨"SP",.pub⟩], τ ⟨"assertion_secret",.fresh⟩]]]]]]]]], .app "sign" [.app "pair" [.pub "Response".toUTF8, .app "pair" [τ ⟨"id_response",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [τ ⟨"id_authnrequest",.fresh⟩, .app "pair" [.pub "Assertion".toUTF8, .app "pair" [τ ⟨"id_assertion",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [.app "pair" [.pub "Subject".toUTF8, .app "pair" [τ ⟨"clientID",.fresh⟩, τ ⟨"id_authnrequest",.fresh⟩]], .app "pair" [.app "pair" [.pub "Audience".toUTF8, τ ⟨"SP",.pub⟩], τ ⟨"assertion_secret",.fresh⟩]]]]]]]]], τ ⟨"ltkIdP",.fresh⟩]]]]]) = signingAlgebra.eval (.pub "PlsAuthAndConsent".toUTF8) at bad
    cases bad

theorem artifactAtClient (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {t σ} (σfire : FiringAt T tr t R[27] σ)
    {client peer} (start : Start (tr := tr) client peer (cls (σ ⟨"tls_session_id_C_IdP",.fresh⟩)))
    (honest : ¬ Comp (tr := tr) peer) :
    ∃ τ u, FiringAt T tr u R[22] τ ∧
      cls (τ ⟨"client_ID_TLS_C_IdP",.fresh⟩) = cls (σ ⟨"tls_session_id_C_IdP",.fresh⟩) ∧
      cls (τ ⟨"url",.pub⟩) = cls (σ ⟨"url",.pub⟩) ∧
      cls (τ ⟨"IdP",.pub⟩) = cls (σ ⟨"Agent",.pub⟩) := by
  obtain ⟨ep,he,τ,u,lt,τfire,emitted⟩ := responseOrigin σfire R[27].premises[1] (List.getElem_mem ..) [σ ⟨"tls_session_id_C_IdP",.fresh⟩, .app "pair" [.app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"Agent",.pub⟩, σ ⟨"messageHandle",.fresh⟩]], σ ⟨"url",.pub⟩]] rfl
  change ep ∈ [(R[16],R[16].conclusions[0].args[0]), (R[18],R[18].conclusions[1].args[0]), (R[20],R[20].conclusions[0].args[0]), (R[21],R[21].conclusions[1].args[0]), (R[22],R[22].conclusions[1].args[0]), (R[23],R[23].conclusions[0].args[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · have tls := subEq emitted [0] (x := τ ⟨"tls_session_id",.fresh⟩) (y := σ ⟨"tls_session_id_C_IdP",.fresh⟩) rfl rfl
    obtain ⟨_,source⟩ := server τfire R[16].premises[2] (List.getElem_mem ..) rfl rfl
    change Start (tr := tr) _ (cls (τ ⟨"Agent",.pub⟩)) (cls (τ ⟨"tls_session_id",.fresh⟩)) at source
    rw [tls] at source
    have corrupt := compromised τfire R[16].premises[1] (List.getElem_mem ..) rfl rfl
    exact (honest ((endpoints valid source start).2 ▸ corrupt)).elim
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
  · exact ⟨τ,u,τfire,subEq emitted [0] rfl rfl,
      subEq emitted [1, 1] rfl rfl,
      subEq emitted [1, 0, 1, 0] rfl rfl⟩
  · have field := subEq emitted [1, 0, 0] (x := .pub "ArtifactResponse".toUTF8) (y := .pub "Artifact".toUTF8) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.pub "ArtifactResponse".toUTF8) = signingAlgebra.eval (.pub "Artifact".toUTF8) at bad
    exact False.elim ((by decide : "ArtifactResponse".toUTF8 ≠ "Artifact".toUTF8) (Term.pub.inj bad))

end SAML_signed_norelaystate_weakid.ResourceURL
