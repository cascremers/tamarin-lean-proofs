import External.saml_sso.Shared.Agreement
import External.saml_sso.Shared.RedirectSession
import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.helper_Either_Honest_or_Compromised_Client
import TamarinDyLean.ProtocolProofs.IndexedBudget

namespace SAML_signed_norelaystate_weakid.Resource
open Tamarin.Semantics GroundExecution Envelope TLS

variable {tr : Trace FV PV E}

theorem resourceResponse (valid : IsTrace T.sig T.protocolAndDeductionRules tr)
    {t σ} (σfire : FiringAt T tr t R[28] σ) : Comp (tr := tr) (cls (σ ⟨"SP",.pub⟩)) ∨
    ∃ τ u, u < t ∧ FiringAt T tr u R[20] τ ∧
      cls (τ ⟨"SP",.pub⟩) = cls (σ ⟨"SP",.pub⟩) ∧
      cls (τ ⟨"client_ID_TLS_C_SP",.fresh⟩) = cls (σ ⟨"tls_session_id_C_SP",.fresh⟩) ∧
      cls (τ ⟨"res",.fresh⟩) = cls (σ ⟨"res",.fresh⟩) ∧ cls (τ ⟨"url",.pub⟩) = cls (σ ⟨"url",.pub⟩) ∧
      cls (τ ⟨"ts_res",.fresh⟩) = cls (σ ⟨"ts_res",.fresh⟩) := by
  obtain ⟨ep,he,w,wTime,wLt,wfire,wEq⟩ := σfire.origin R[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[27],R[27].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace wEq := congrArg (fun f : GFact FV PV E => f.args) wEq
  change [cls (w ⟨"C",.pub⟩),cls (w ⟨"SP",.pub⟩),cls (w ⟨"IdP",.pub⟩),cls (w ⟨"client_session_id",.fresh⟩),cls (w ⟨"tls_session_id_C_SP",.fresh⟩)] = [cls (σ ⟨"C",.pub⟩),cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩),cls (σ ⟨"client_session_id",.fresh⟩),cls (σ ⟨"tls_session_id_C_SP",.fresh⟩)] at wEq
  simp only [List.cons.injEq,and_true] at wEq
  have cl := client wfire R[27].premises[2] (List.getElem_mem ..) rfl rfl
  change Start (tr := tr) _ (cls (w ⟨"SP",.pub⟩)) (cls (w ⟨"tls_session_id_C_SP",.fresh⟩)) at cl
  rw [wEq.2.1,wEq.2.2.2.2] at cl
  obtain ⟨ep,he,τ,u,lt,τfire,emitted⟩ := responseOrigin σfire R[28].premises[1] (List.getElem_mem ..) [σ ⟨"tls_session_id_C_SP",.fresh⟩, .app "pair" [σ ⟨"res",.fresh⟩, .app "pair" [σ ⟨"url",.pub⟩, σ ⟨"ts_res",.fresh⟩]]] rfl
  change ep ∈ [(R[16],R[16].conclusions[0].args[0]), (R[18],R[18].conclusions[1].args[0]), (R[20],R[20].conclusions[0].args[0]), (R[21],R[21].conclusions[1].args[0]), (R[22],R[22].conclusions[1].args[0]), (R[23],R[23].conclusions[0].args[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · have session := subEq emitted [0] (x := τ ⟨"tls_session_id",.fresh⟩) (y := σ ⟨"tls_session_id_C_SP",.fresh⟩) rfl rfl
    obtain ⟨_,sv⟩ := server τfire R[16].premises[2] (List.getElem_mem ..) rfl rfl
    have corrupt := compromised τfire R[16].premises[1] (List.getElem_mem ..) rfl rfl
    change Start (tr := tr) _ (cls (τ ⟨"Agent",.pub⟩)) (cls (τ ⟨"tls_session_id",.fresh⟩)) at sv
    rw [session] at sv
    exact Or.inl ((endpoints valid sv cl).2 ▸ corrupt)
  · have field := subEq emitted [1, 0] (x := τ ⟨"IdP",.pub⟩) (y := σ ⟨"res",.fresh⟩) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (τ ⟨"IdP",.pub⟩) = signingAlgebra.eval (σ ⟨"res",.fresh⟩) at bad
    obtain ⟨valX,eqX⟩ := τfire.sorted (⟨"IdP",.pub⟩ : Var)
    change τ ⟨"IdP",.pub⟩ = .pub valX at eqX
    rw [eqX] at bad
    obtain ⟨valY,eqY⟩ := σfire.sorted (⟨"res",.fresh⟩ : Var)
    change σ ⟨"res",.fresh⟩ = .fresh valY at eqY
    rw [eqY] at bad
    cases bad
  · have session := subEq emitted [0] (x := τ ⟨"client_ID_TLS_C_SP",.fresh⟩) (y := σ ⟨"tls_session_id_C_SP",.fresh⟩) rfl rfl
    obtain ⟨ep,he,x,xTime,xLt,xfire,xEq⟩ := τfire.origin R[20].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[19],R[19].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    replace xEq := congrArg (fun f : GFact FV PV E => f.args) xEq
    change [cls (x ⟨"SP",.pub⟩),cls (x ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [x ⟨"id_authnrequest",.fresh⟩, .app "pair" [x ⟨"SP",.pub⟩, x ⟨"IdP",.pub⟩]]]),cls (x ⟨"url",.pub⟩),cls (.app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [x ⟨"id_artifactresolve",.fresh⟩, .app "pair" [x ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [x ⟨"IdP",.pub⟩, x ⟨"messageHandle",.fresh⟩]]]]]),cls (x ⟨"client_ID_TLS_C_SP",.fresh⟩),cls (x ⟨"client_ID_TLS_SP_IdP",.fresh⟩)] = [cls (τ ⟨"SP",.pub⟩),cls (τ ⟨"IdP",.pub⟩),cls (.app "pair" [.pub "AuthnRequest".toUTF8, .app "pair" [τ ⟨"id_authnrequest",.fresh⟩, .app "pair" [τ ⟨"SP",.pub⟩, τ ⟨"IdP",.pub⟩]]]),cls (τ ⟨"url",.pub⟩),cls (.app "pair" [.pub "ArtifactResolve".toUTF8, .app "pair" [τ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [τ ⟨"SP",.pub⟩, .app "pair" [.pub "Artifact".toUTF8, .app "pair" [τ ⟨"IdP",.pub⟩, τ ⟨"messageHandle",.fresh⟩]]]]]),cls (τ ⟨"client_ID_TLS_C_SP",.fresh⟩),cls (τ ⟨"client_ID_TLS_SP_IdP",.fresh⟩)] at xEq
    simp only [List.cons.injEq,and_true] at xEq
    obtain ⟨_,sv⟩ := server xfire R[19].premises[4] (List.getElem_mem ..) rfl rfl
    change Start (tr := tr) _ (cls (x ⟨"SP",.pub⟩)) (cls (x ⟨"client_ID_TLS_C_SP",.fresh⟩)) at sv
    rw [xEq.1,xEq.2.2.2.2.2.1,session] at sv
    right
    exact ⟨τ,u,lt,τfire,(endpoints valid sv cl).2,session,
      subEq emitted [1,0] rfl rfl,subEq emitted [1,1,0] rfl rfl,subEq emitted [1,1,1] rfl rfl⟩
  · have field := subEq emitted [1, 0] (x := .pub "PlsAuthAndConsent".toUTF8) (y := σ ⟨"res",.fresh⟩) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.pub "PlsAuthAndConsent".toUTF8) = signingAlgebra.eval (σ ⟨"res",.fresh⟩) at bad
    obtain ⟨valY,eqY⟩ := σfire.sorted (⟨"res",.fresh⟩ : Var)
    change σ ⟨"res",.fresh⟩ = .fresh valY at eqY
    rw [eqY] at bad
    cases bad
  · have field := subEq emitted [1, 0] (x := .app "pair" [.pub "Artifact".toUTF8, .app "pair" [τ ⟨"IdP",.pub⟩, τ ⟨"messageHandle",.fresh⟩]]) (y := σ ⟨"res",.fresh⟩) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.app "pair" [.pub "Artifact".toUTF8, .app "pair" [τ ⟨"IdP",.pub⟩, τ ⟨"messageHandle",.fresh⟩]]) = signingAlgebra.eval (σ ⟨"res",.fresh⟩) at bad
    obtain ⟨valY,eqY⟩ := σfire.sorted (⟨"res",.fresh⟩ : Var)
    change σ ⟨"res",.fresh⟩ = .fresh valY at eqY
    rw [eqY] at bad
    cases bad
  · have field := subEq emitted [1, 0] (x := .app "pair" [.pub "ArtifactResponse".toUTF8, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [τ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [.app "pair" [.pub "Response".toUTF8, .app "pair" [τ ⟨"id_response",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [τ ⟨"id_authnrequest",.fresh⟩, .app "pair" [.pub "Assertion".toUTF8, .app "pair" [τ ⟨"id_assertion",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [.app "pair" [.pub "Subject".toUTF8, .app "pair" [τ ⟨"clientID",.fresh⟩, τ ⟨"id_authnrequest",.fresh⟩]], .app "pair" [.app "pair" [.pub "Audience".toUTF8, τ ⟨"SP",.pub⟩], τ ⟨"assertion_secret",.fresh⟩]]]]]]]]], .app "sign" [.app "pair" [.pub "Response".toUTF8, .app "pair" [τ ⟨"id_response",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [τ ⟨"id_authnrequest",.fresh⟩, .app "pair" [.pub "Assertion".toUTF8, .app "pair" [τ ⟨"id_assertion",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [.app "pair" [.pub "Subject".toUTF8, .app "pair" [τ ⟨"clientID",.fresh⟩, τ ⟨"id_authnrequest",.fresh⟩]], .app "pair" [.app "pair" [.pub "Audience".toUTF8, τ ⟨"SP",.pub⟩], τ ⟨"assertion_secret",.fresh⟩]]]]]]]]], τ ⟨"ltkIdP",.fresh⟩]]]]]) (y := σ ⟨"res",.fresh⟩) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.app "pair" [.pub "ArtifactResponse".toUTF8, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [τ ⟨"id_artifactresolve",.fresh⟩, .app "pair" [.app "pair" [.pub "Response".toUTF8, .app "pair" [τ ⟨"id_response",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [τ ⟨"id_authnrequest",.fresh⟩, .app "pair" [.pub "Assertion".toUTF8, .app "pair" [τ ⟨"id_assertion",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [.app "pair" [.pub "Subject".toUTF8, .app "pair" [τ ⟨"clientID",.fresh⟩, τ ⟨"id_authnrequest",.fresh⟩]], .app "pair" [.app "pair" [.pub "Audience".toUTF8, τ ⟨"SP",.pub⟩], τ ⟨"assertion_secret",.fresh⟩]]]]]]]]], .app "sign" [.app "pair" [.pub "Response".toUTF8, .app "pair" [τ ⟨"id_response",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [τ ⟨"id_authnrequest",.fresh⟩, .app "pair" [.pub "Assertion".toUTF8, .app "pair" [τ ⟨"id_assertion",.fresh⟩, .app "pair" [τ ⟨"IdP",.pub⟩, .app "pair" [.app "pair" [.pub "Subject".toUTF8, .app "pair" [τ ⟨"clientID",.fresh⟩, τ ⟨"id_authnrequest",.fresh⟩]], .app "pair" [.app "pair" [.pub "Audience".toUTF8, τ ⟨"SP",.pub⟩], τ ⟨"assertion_secret",.fresh⟩]]]]]]]]], τ ⟨"ltkIdP",.fresh⟩]]]]]) = signingAlgebra.eval (σ ⟨"res",.fresh⟩) at bad
    obtain ⟨valY,eqY⟩ := σfire.sorted (⟨"res",.fresh⟩ : Var)
    change σ ⟨"res",.fresh⟩ = .fresh valY at eqY
    rw [eqY] at bad
    cases bad

/-- Find the original client session for the artifact redirect. -/
theorem redirectStartFields {t σ} (σfire : FiringAt T tr t R[27] σ) :
    ∃ τ u, FiringAt T tr u R[24] τ ∧
      cls (τ ⟨"C",.pub⟩) = cls (σ ⟨"C",.pub⟩) ∧
      cls (τ ⟨"SP",.pub⟩) = cls (σ ⟨"SP",.pub⟩) ∧
      cls (τ ⟨"client_session_id",.fresh⟩) = cls (σ ⟨"client_session_id",.fresh⟩) := by
  obtain ⟨ep,he,x,xTime,xLt,xfire,xEq⟩ := σfire.origin R[27].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[26],R[26].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace xEq := congrArg (fun f : GFact FV PV E => f.args) xEq
  change [cls (x ⟨"C",.pub⟩),cls (x ⟨"SP",.pub⟩),cls (x ⟨"IdP",.pub⟩),cls (x ⟨"client_session_id",.fresh⟩),cls (x ⟨"tls_session_id_C_IdP_1",.fresh⟩)] = [cls (σ ⟨"C",.pub⟩),cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩),cls (σ ⟨"client_session_id",.fresh⟩),cls (σ ⟨"tls_session_id_C_IdP",.fresh⟩)] at xEq
  simp only [List.cons.injEq,and_true] at xEq
  obtain ⟨ep,he,y,yTime,yLt,yfire,yEq⟩ := xfire.origin R[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[25],R[25].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace yEq := congrArg (fun f : GFact FV PV E => f.args) yEq
  change [cls (y ⟨"C",.pub⟩),cls (y ⟨"SP",.pub⟩),cls (y ⟨"IdP",.pub⟩),cls (y ⟨"client_session_id",.fresh⟩),cls (y ⟨"tls_session_id_C_IdP",.fresh⟩)] = [cls (x ⟨"C",.pub⟩),cls (x ⟨"SP",.pub⟩),cls (x ⟨"IdP",.pub⟩),cls (x ⟨"client_session_id",.fresh⟩),cls (x ⟨"tls_session_id_C_IdP",.fresh⟩)] at yEq
  simp only [List.cons.injEq,and_true] at yEq
  obtain ⟨ep,he,z,zTime,zLt,zfire,zEq⟩ := yfire.origin R[25].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[24],R[24].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace zEq := congrArg (fun f : GFact FV PV E => f.args) zEq
  change [cls (z ⟨"C",.pub⟩),cls (z ⟨"SP",.pub⟩),cls (z ⟨"client_session_id",.fresh⟩),cls (z ⟨"tls_session_id_C_SP",.fresh⟩)] = [cls (y ⟨"C",.pub⟩),cls (y ⟨"SP",.pub⟩),cls (y ⟨"client_session_id",.fresh⟩),cls (y ⟨"tls_session_id_C_SP",.fresh⟩)] at zEq
  simp only [List.cons.injEq,and_true] at zEq
  exact ⟨z,zTime,zfire,zEq.1.trans (yEq.1.trans xEq.1),
    zEq.2.1.trans (yEq.2.1.trans xEq.2.1),zEq.2.2.1.trans (yEq.2.2.2.1.trans xEq.2.2.2.1)⟩

theorem redirectStart {t σ} (σfire : FiringAt T tr t R[27] σ) :
    ∃ τ u, FiringAt T tr u R[24] τ ∧
      cls (τ ⟨"C",.pub⟩) = cls (σ ⟨"C",.pub⟩) ∧
      cls (τ ⟨"client_session_id",.fresh⟩) = cls (σ ⟨"client_session_id",.fresh⟩) := by
  obtain ⟨τ,u,fire,agent,_,sid⟩ := redirectStartFields σfire
  exact ⟨τ,u,fire,agent,sid⟩

theorem redirectHonest (adm : SamlClientSP.commonTheory.IsAdmissibleTrace tr) {t σ} (σfire : FiringAt T tr t R[27] σ) :
    ¬ Comp (tr := tr) (cls (σ ⟨"C",.pub⟩)) := by
  obtain ⟨x,xt,xfire,agent,_⟩ := redirectStart σfire
  obtain ⟨ep,he,y,yTime,yLt,yfire,yEq⟩ := xfire.origin R[24].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[4],R[4].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace yEq := congrArg (fun f : GFact FV PV E => f.args) yEq
  change [cls (y ⟨"C",.pub⟩)] = [cls (x ⟨"C",.pub⟩)] at yEq
  simp only [List.cons.injEq,and_true] at yEq
  have honest := yfire.action R[4].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "Initialize_Client" [cls (y ⟨"C",.pub⟩)]) _ at honest
  rw [yEq,agent] at honest
  intro ⟨u,corrupt⟩
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  exact SAML_signed_norelaystate_weakid_ClientSP.helper_Either_Honest_or_Compromised_Client.proof tr adm θ b.sorted (σ ⟨"C",.pub⟩)
    (T.built_term (by intro h; contradiction) σfire.sorted (.var ⟨"C",.pub⟩) (by decide +kernel)) u yTime ⟨corrupt,honest⟩

theorem redirectTime (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {i j : Rat} {a b : GFact FV PV E}
    (na : a.name = "Client_Artifact_Redirect") (nb : b.name = "Client_Artifact_Redirect") {id : Q}
    (fa : a.args[3]? = some id) (fb : b.args[3]? = some id)
    (first : tr.actionOccursAt a i) (second : tr.actionOccursAt b j) : i = j := by
  apply IndexedBudget.uniqueTime (T := T) [("Client_State_1",2),("Client_State_2",3),("Client_State_3",3)]
    [("Client_Artifact_Redirect",3)] (by decide +kernel) (by decide +kernel) valid id _ _ first second
  · simpa [IndexedBudget.field,na] using fa
  · simpa [IndexedBudget.field,nb] using fb

theorem redirectFieldsForClientSP (adm : SamlClientSP.commonTheory.IsAdmissibleTrace tr) {t v σ w}
    (σfire : FiringAt T tr t R[19] σ) (wfire : FiringAt T tr v R[27] w)
    (session : cls (σ ⟨"client_ID_TLS_C_SP",.fresh⟩) = cls (w ⟨"tls_session_id_C_SP",.fresh⟩)) :
    v < t ∧ cls (σ ⟨"IdP",.pub⟩) = cls (w ⟨"Agent",.pub⟩) ∧
      cls (σ ⟨"messageHandle",.fresh⟩) = cls (w ⟨"messageHandle",.fresh⟩) := by
  have cl := client wfire R[27].premises[2] (List.getElem_mem ..) rfl rfl
  obtain ⟨ep,he,τ,u,lt,τfire,emitted⟩ := requestOrigin σfire R[19].premises[5] (List.getElem_mem ..) [σ ⟨"SP",.pub⟩, σ ⟨"client_ID_TLS_C_SP",.fresh⟩, .app "pair" [.app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"messageHandle",.fresh⟩]], σ ⟨"url",.pub⟩]] rfl
  change ep ∈ [(R[13],R[13].conclusions[0].args[0]), (R[19],R[19].conclusions[1].args[0]), (R[24],R[24].conclusions[1].args[0]), (R[25],R[25].conclusions[1].args[0]), (R[26],R[26].conclusions[1].args[0]), (R[27],R[27].conclusions[1].args[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · have tls := subEq emitted [1] (x := τ ⟨"tls_session_id",.fresh⟩) (y := σ ⟨"client_ID_TLS_C_SP",.fresh⟩) rfl rfl
    have sender := client τfire R[13].premises[1] (List.getElem_mem ..) rfl rfl
    change Start (tr := tr) (cls (τ ⟨"Agent",.pub⟩)) _ (cls (τ ⟨"tls_session_id",.fresh⟩)) at sender
    rw [tls,session] at sender
    have idEq := (endpoints adm.1 sender cl).1
    have corrupt := compromised τfire R[13].premises[2] (List.getElem_mem ..) rfl rfl
    change cls (τ ⟨"Agent",.pub⟩) = cls (w ⟨"C",.pub⟩) at idEq
    change Comp (tr := tr) (cls (τ ⟨"Agent",.pub⟩)) at corrupt
    rw [idEq] at corrupt
    exact False.elim (redirectHonest adm wfire corrupt)
  · have field := subEq emitted [2, 0, 0] (x := .pub "ArtifactResolve".toUTF8) (y := .pub "Artifact".toUTF8) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.pub "ArtifactResolve".toUTF8) = signingAlgebra.eval (.pub "Artifact".toUTF8) at bad
    exact False.elim ((by decide : "ArtifactResolve".toUTF8 ≠ "Artifact".toUTF8) (Term.pub.inj bad))
  · have field := subEq emitted [2, 0] (x := .pub "ResourceRequest".toUTF8) (y := .app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.pub "ResourceRequest".toUTF8) = signingAlgebra.eval (.app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]) at bad
    cases bad
  · have field := subEq emitted [2, 0] (x := τ ⟨"IdP",.pub⟩) (y := .app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (τ ⟨"IdP",.pub⟩) = signingAlgebra.eval (.app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]) at bad
    obtain ⟨valX,eqX⟩ := τfire.sorted (⟨"IdP",.pub⟩ : Var)
    change τ ⟨"IdP",.pub⟩ = .pub valX at eqX
    rw [eqX] at bad
    cases bad
  · have field := subEq emitted [2, 0] (x := .pub "IAuthAndConsent".toUTF8) (y := .app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.pub "IAuthAndConsent".toUTF8) = signingAlgebra.eval (.app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"messageHandle",.fresh⟩]]) at bad
    cases bad
  · have tls := subEq emitted [1] (x := τ ⟨"tls_session_id_C_SP",.fresh⟩) (y := σ ⟨"client_ID_TLS_C_SP",.fresh⟩) rfl rfl
    obtain rfl := RedirectSession.unique adm.1 τfire wfire (tls.trans session)
    have same := Theory.sameTimeAction adm.1 "Https_Request" (by decide +kernel) rfl rfl
      (τfire.action R[27].actions[1] (List.getElem_mem ..)) (wfire.action R[27].actions[1] (List.getElem_mem ..))
    have msg := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) same)
    have i : cls (τ ⟨"Agent",.pub⟩) = cls (σ ⟨"IdP",.pub⟩) := subEq emitted [2,0,1,0] rfl rfl
    have h : cls (τ ⟨"messageHandle",.fresh⟩) = cls (σ ⟨"messageHandle",.fresh⟩) := subEq emitted [2,0,1,1] rfl rfl
    exact ⟨lt,i.symm.trans (subEq msg [2,0,1,0] rfl rfl),h.symm.trans (subEq msg [2,0,1,1] rfl rfl)⟩

theorem redirectFields (adm : T.IsAdmissibleTrace tr) {t v σ w}
    (σfire : FiringAt T tr t R[19] σ) (wfire : FiringAt T tr v R[27] w)
    (session : cls (σ ⟨"client_ID_TLS_C_SP",.fresh⟩) = cls (w ⟨"tls_session_id_C_SP",.fresh⟩)) :
    v < t ∧ cls (σ ⟨"IdP",.pub⟩) = cls (w ⟨"Agent",.pub⟩) ∧
      cls (σ ⟨"messageHandle",.fresh⟩) = cls (w ⟨"messageHandle",.fresh⟩) :=
  redirectFieldsForClientSP (SamlClientSP.ofExecutables adm) σfire wfire session

theorem redirectBefore (adm : T.IsAdmissibleTrace tr) {t v σ w}
    (σfire : FiringAt T tr t R[19] σ) (wfire : FiringAt T tr v R[27] w)
    (session : cls (σ ⟨"client_ID_TLS_C_SP",.fresh⟩) = cls (w ⟨"tls_session_id_C_SP",.fresh⟩)) : v < t :=
  (redirectFields adm σfire wfire session).1

end SAML_signed_norelaystate_weakid.Resource
