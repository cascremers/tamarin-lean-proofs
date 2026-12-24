import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.HandleSecrecy

namespace SAML_signed_norelaystate_weakid.Handles
open Tamarin.Semantics GroundExecution Envelope TLS Identity
variable {tr : Trace FV PV E}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem matchingRedirect {ρ τ : GSubst FV PV} {tag : Nat}
    (allocated : ρ ⟨"messageHandle",.fresh⟩ = .fresh tag)
    (matchHandle : cls (τ ⟨"messageHandle",.fresh⟩) = handle ρ)
    (safe : GuardedEnvelope.Safe true tag (guard ρ) (GuardedEnvelope.respects true _ _ (by decide +kernel)) cols
      (R[27].premises[1].inst E τ)) :
    guard ρ (cls (τ ⟨"tls_session_id_C_IdP",.fresh⟩)) (contents R[27].premises[1].args[0] τ) = true := by
  cases mask : guard ρ (cls (τ ⟨"tls_session_id_C_IdP",.fresh⟩)) (contents R[27].premises[1].args[0] τ) with
  | true => rfl
  | false =>
    have data := safe _ (List.mem_singleton_self _)
    change ((GuardedEnvelope.model true tag (guard ρ)).eval (.app "https_response" [τ ⟨"tls_session_id_C_IdP",.fresh⟩, .app "pair" [.app "pair" [.pub "Artifact".toUTF8, .app "pair" [τ ⟨"Agent",.pub⟩, τ ⟨"messageHandle",.fresh⟩]], τ ⟨"url",.pub⟩]])).2 = Exposure.clear at data
    have exposed := (GuardedEnvelope.visibleResponse true tag (guard ρ) _ _ mask).symm.trans data
    have bit := congrFun exposed [false,true,true]
    let ok := GuardedEnvelope.respects true tag (guard ρ) (E := E) (by decide +kernel)
    change ((GuardedEnvelope.model true tag (guard ρ)).onClass ok (cls (τ ⟨"messageHandle",.fresh⟩))).2 [] = false at bit
    rw [matchHandle] at bit
    unfold handle at bit
    rw [allocated] at bit
    change decide (tag = tag) = false at bit
    simp at bit

/-- Presentation of the issued handle at the provider identifies the browser
redirect and the TLS session on which that browser sent it. -/
theorem presentation (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {i ρ} (src : FiringAt T tr i R[22] ρ)
    {agent} (owner : Assigned tr agent (cls (ρ ⟨"clientID",.fresh⟩))) (clientHonest : ¬ Comp (tr := tr) agent)
    (spHonest : ¬ Comp (tr := tr) (service ρ)) (idpHonest : ¬ Comp (tr := tr) (issuer ρ))
    {t σ} (σfire : FiringAt T tr t R[19] σ) (matching : cls (σ ⟨"messageHandle",.fresh⟩) = handle ρ) :
    ∃ τ u, FiringAt T tr u R[27] τ ∧ cls (τ ⟨"C",.pub⟩) = agent ∧ cls (τ ⟨"SP",.pub⟩) = service ρ ∧
      cls (τ ⟨"IdP",.pub⟩) = issuer ρ ∧ cls (τ ⟨"Agent",.pub⟩) = issuer ρ ∧
      cls (τ ⟨"tls_session_id_C_SP",.fresh⟩) = cls (σ ⟨"client_ID_TLS_C_SP",.fresh⟩) ∧ cls (τ ⟨"url",.pub⟩) = cls (σ ⟨"url",.pub⟩) := by
  obtain ⟨tag,fresh⟩ := src.sorted ⟨"messageHandle",.fresh⟩
  change ρ ⟨"messageHandle",.fresh⟩ = .fresh tag at fresh
  obtain ⟨ep,he,τ,u,lt,τfire,emitted⟩ := requestOrigin σfire R[19].premises[5] (List.getElem_mem ..) [σ ⟨"SP",.pub⟩, σ ⟨"client_ID_TLS_C_SP",.fresh⟩, .app "pair" [.app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"messageHandle",.fresh⟩]], σ ⟨"url",.pub⟩]] rfl
  change ep ∈ [(R[13],R[13].conclusions[0].args[0]), (R[19],R[19].conclusions[1].args[0]), (R[24],R[24].conclusions[1].args[0]), (R[25],R[25].conclusions[1].args[0]), (R[26],R[26].conclusions[1].args[0]), (R[27],R[27].conclusions[1].args[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · have body := subEq emitted [2] (x := τ ⟨"message",.msg⟩) (y := .app "pair" [.app "pair" [.pub "Artifact".toUTF8, .app "pair" [σ ⟨"IdP",.pub⟩, σ ⟨"messageHandle",.fresh⟩]], σ ⟨"url",.pub⟩]) rfl rfl
    have safe := privateInput valid src owner clientHonest spHonest idpHonest τfire R[13].premises[0] (List.getElem_mem ..) fresh
    have data := safe (cls (τ ⟨"message",.msg⟩)) (List.mem_singleton_self _)
    rw [body] at data
    have bit := congrFun data [false,true,true]
    let ok := GuardedEnvelope.respects true tag (guard ρ) (E := E) (by decide +kernel)
    change ((GuardedEnvelope.model true tag (guard ρ)).onClass ok (cls (σ ⟨"messageHandle",.fresh⟩))).2 [] = false at bit
    rw [matching] at bit
    unfold handle at bit
    rw [fresh] at bit
    change decide (tag = tag) = false at bit
    simp at bit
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
  · have used := subEq emitted [2,0,1,1] (x := τ ⟨"messageHandle",.fresh⟩) (y := σ ⟨"messageHandle",.fresh⟩) rfl rfl
    have safe := privateInput valid src owner clientHonest spHonest idpHonest τfire R[27].premises[1] (List.getElem_mem ..) fresh
    have hit := matchingRedirect fresh (used.trans matching) safe
    have parts := (artifact (ρ := ρ) (idp := τ ⟨"Agent",.pub⟩) (body := contents R[27].premises[1].args[0] τ) rfl).mp hit
    simp only [isSession τfire "tls_session_id_C_IdP",ite_true] at parts
    obtain ⟨w,_,sent,agentEq,sp,idp,tls⟩ := Credentials.sender valid src owner clientHonest idpHonest
    have parties := Credentials.redirectParticipantsOnSession valid τfire sent (parts.2.trans tls.symm)
    exact ⟨τ,u,τfire,parties.1.trans agentEq,parties.2.1.trans sp,parties.2.2.trans idp,parts.1,
      subEq emitted [1] rfl rfl,subEq emitted [2,1] rfl rfl⟩

end SAML_signed_norelaystate_weakid.Handles
