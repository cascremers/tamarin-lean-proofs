import External.saml_sso.Shared.Consent

namespace SAML_signed_norelaystate_weakid.ClientRegistration
open Tamarin.Semantics GroundExecution Envelope TLS Identity Resource
variable {tr : Trace FV PV E}

def Registered (tr : Trace FV PV E) (sp idp : Q) := ∃ t, tr.actionOccursAt (row "Register_SP_at_IdP" [sp,idp]) t

theorem registration {t σ} (σfire : FiringAt T tr t R[18] σ) :
    Registered tr (cls (σ ⟨"SP",.pub⟩)) (cls (σ ⟨"IdP",.pub⟩)) := by
  obtain ⟨ep,he,w,wTime,wLt,wfire,wEq⟩ := σfire.origin R[18].premises[2] (List.getElem_mem ..)
  change ep ∈ [(R[11],R[11].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace wEq := congrArg (fun f : GFact FV PV E => f.args) wEq
  change [cls (w ⟨"SP",.pub⟩),cls (w ⟨"IdP",.pub⟩)] = [cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩)] at wEq
  simp only [List.cons.injEq,and_true] at wEq
  have registered := wfire.action R[11].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "Register_SP_at_IdP" [cls (w ⟨"SP",.pub⟩),cls (w ⟨"IdP",.pub⟩)]) _ at registered
  rw [wEq.1,wEq.2] at registered
  exact ⟨wTime,registered⟩

private theorem receivedRegistration (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {t σ} (σfire : FiringAt T tr t R[25] σ) :
    Comp (tr := tr) (cls (σ ⟨"SP",.pub⟩)) ∨ Registered tr (cls (σ ⟨"SP",.pub⟩)) (cls (σ ⟨"IdP",.pub⟩)) := by
  obtain ⟨ep,he,w,wTime,wLt,wfire,wEq⟩ := σfire.origin R[25].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[24],R[24].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace wEq := congrArg (fun f : GFact FV PV E => f.args) wEq
  change [cls (w ⟨"C",.pub⟩),cls (w ⟨"SP",.pub⟩),cls (w ⟨"client_session_id",.fresh⟩),cls (w ⟨"tls_session_id_C_SP",.fresh⟩)] = [cls (σ ⟨"C",.pub⟩),cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"client_session_id",.fresh⟩),cls (σ ⟨"tls_session_id_C_SP",.fresh⟩)] at wEq
  simp only [List.cons.injEq,and_true] at wEq
  have cl := client wfire R[24].premises[3] (List.getElem_mem ..) rfl rfl
  change Start (tr := tr) _ (cls (w ⟨"SP",.pub⟩)) (cls (w ⟨"tls_session_id_C_SP",.fresh⟩)) at cl
  rw [wEq.2.1,wEq.2.2.2] at cl
  obtain ⟨ep,he,τ,u,lt,τfire,emitted⟩ := responseOrigin σfire R[25].premises[2] (List.getElem_mem ..) [σ ⟨"tls_session_id_C_SP",.fresh⟩, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [σ ⟨"url",.pub⟩, .app "pair" [.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [σ ⟨"SP1",.pub⟩, σ ⟨"IdP1",.pub⟩]]], .app "sign" [.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [σ ⟨"id_authnrequest",.fresh⟩, .app "pair" [σ ⟨"SP1",.pub⟩, σ ⟨"IdP1",.pub⟩]]], σ ⟨"ltkSP1",.fresh⟩]]]]] rfl
  change ep ∈ [(R[16],R[16].conclusions[0].args[0]), (R[18],R[18].conclusions[1].args[0]), (R[20],R[20].conclusions[0].args[0]), (R[21],R[21].conclusions[1].args[0]), (R[22],R[22].conclusions[1].args[0]), (R[23],R[23].conclusions[0].args[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · have tls := subEq emitted [0] (x := τ ⟨"tls_session_id",.fresh⟩) (y := σ ⟨"tls_session_id_C_SP",.fresh⟩) rfl rfl
    obtain ⟨_,sv⟩ := server τfire R[16].premises[2] (List.getElem_mem ..) rfl rfl
    change Start (tr := tr) _ (cls (τ ⟨"Agent",.pub⟩)) (cls (τ ⟨"tls_session_id",.fresh⟩)) at sv
    rw [tls] at sv
    have serverEq := (endpoints valid sv cl).2
    have bad := compromised τfire R[16].premises[1] (List.getElem_mem ..) rfl rfl
    change Comp (tr := tr) (cls (τ ⟨"Agent",.pub⟩)) at bad
    exact Or.inl (serverEq ▸ bad)
  · have tls := subEq emitted [0] (x := τ ⟨"tls_session_id_C_SP",.fresh⟩) (y := σ ⟨"tls_session_id_C_SP",.fresh⟩) rfl rfl
    obtain ⟨_,sv⟩ := server τfire R[18].premises[4] (List.getElem_mem ..) rfl rfl
    change Start (tr := tr) _ (cls (τ ⟨"SP",.pub⟩)) (cls (τ ⟨"tls_session_id_C_SP",.fresh⟩)) at sv
    rw [tls] at sv
    have serverEq := (endpoints valid sv cl).2
    have idp : cls (τ ⟨"IdP",.pub⟩) = cls (σ ⟨"IdP",.pub⟩) := subEq emitted [1,0] rfl rfl
    have reg := registration τfire
    rw [serverEq,idp] at reg
    exact Or.inr reg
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

theorem finishRegistration (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {t σ} (σfire : FiringAt T tr t R[28] σ) :
    Comp (tr := tr) (cls (σ ⟨"SP",.pub⟩)) ∨ Registered tr (cls (σ ⟨"SP",.pub⟩)) (cls (σ ⟨"IdP",.pub⟩)) := by
  obtain ⟨ep,he,w,wTime,wLt,wfire,wEq⟩ := σfire.origin R[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[27],R[27].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace wEq := congrArg (fun f : GFact FV PV E => f.args) wEq
  change [cls (w ⟨"C",.pub⟩),cls (w ⟨"SP",.pub⟩),cls (w ⟨"IdP",.pub⟩),cls (w ⟨"client_session_id",.fresh⟩),cls (w ⟨"tls_session_id_C_SP",.fresh⟩)] = [cls (σ ⟨"C",.pub⟩),cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩),cls (σ ⟨"client_session_id",.fresh⟩),cls (σ ⟨"tls_session_id_C_SP",.fresh⟩)] at wEq
  simp only [List.cons.injEq,and_true] at wEq
  obtain ⟨ep,he,x,xTime,xLt,xfire,xEq⟩ := wfire.origin R[27].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[26],R[26].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace xEq := congrArg (fun f : GFact FV PV E => f.args) xEq
  change [cls (x ⟨"C",.pub⟩),cls (x ⟨"SP",.pub⟩),cls (x ⟨"IdP",.pub⟩),cls (x ⟨"client_session_id",.fresh⟩),cls (x ⟨"tls_session_id_C_IdP_1",.fresh⟩)] = [cls (w ⟨"C",.pub⟩),cls (w ⟨"SP",.pub⟩),cls (w ⟨"IdP",.pub⟩),cls (w ⟨"client_session_id",.fresh⟩),cls (w ⟨"tls_session_id_C_IdP",.fresh⟩)] at xEq
  simp only [List.cons.injEq,and_true] at xEq
  obtain ⟨ep,he,y,yTime,yLt,yfire,yEq⟩ := xfire.origin R[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[25],R[25].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace yEq := congrArg (fun f : GFact FV PV E => f.args) yEq
  change [cls (y ⟨"C",.pub⟩),cls (y ⟨"SP",.pub⟩),cls (y ⟨"IdP",.pub⟩),cls (y ⟨"client_session_id",.fresh⟩),cls (y ⟨"tls_session_id_C_IdP",.fresh⟩)] = [cls (x ⟨"C",.pub⟩),cls (x ⟨"SP",.pub⟩),cls (x ⟨"IdP",.pub⟩),cls (x ⟨"client_session_id",.fresh⟩),cls (x ⟨"tls_session_id_C_IdP",.fresh⟩)] at yEq
  simp only [List.cons.injEq,and_true] at yEq
  have earlier := receivedRegistration valid yfire
  rw [yEq.2.1,xEq.2.1,wEq.2.1,yEq.2.2.1,xEq.2.2.1,wEq.2.2.1] at earlier
  exact earlier

end SAML_signed_norelaystate_weakid.ClientRegistration
