import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.CredentialSecrecy
import External.saml_sso.Shared.Identity

namespace SAML_signed_norelaystate_weakid.Credentials
open Tamarin.Semantics GroundExecution Envelope TLS Identity
variable {tr : Trace FV PV E}
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem registration (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {t σ}
    (fire : FiringAt T tr t R[22] σ) {agent} (owner : Assigned tr agent (cls (σ ⟨"clientID",.fresh⟩)))
    (clientHonest : ¬ Comp (tr := tr) agent) (idpHonest : ¬ Comp (tr := tr) (cls (σ ⟨"IdP",.pub⟩))) :
    ∃ ρ i, FiringAt T tr i R[5] ρ ∧ cls (ρ ⟨"IdP",.pub⟩) = cls (σ ⟨"IdP",.pub⟩) ∧
      cls (ρ ⟨"clientSecret",.fresh⟩) = cls (σ ⟨"clientSecret",.fresh⟩) := by
  obtain ⟨ep,he,ρ,i,_,before,eq⟩ := fire.origin R[22].premises[1] (List.getElem_mem ..)
  change ep ∈ [(R[5],R[5].conclusions[0]),(R[6],R[6].conclusions[0]),(R[7],R[7].conclusions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl
  all_goals
    have parts := congrArg (fun f : GFact FV PV E => f.args) eq
    change [cls (ρ ⟨"IdP",.pub⟩),cls (ρ ⟨"clientID",.fresh⟩),cls (ρ ⟨"clientSecret",.fresh⟩)] =
      [cls (σ ⟨"IdP",.pub⟩),cls (σ ⟨"clientID",.fresh⟩),cls (σ ⟨"clientSecret",.fresh⟩)] at parts
    simp only [List.cons.injEq,and_true] at parts
  · exact ⟨ρ,i,before,parts.1,parts.2.2⟩
  · have assignedAt := assigned before R[6].premises[2] (List.getElem_mem ..) rfl rfl
    change Assigned tr (cls (ρ ⟨"C",.pub⟩)) (cls (ρ ⟨"clientID",.fresh⟩)) at assignedAt
    rw [parts.2.1] at assignedAt
    have identity := sameAgent valid assignedAt owner
    have corrupt := compromised before R[6].premises[0] (List.getElem_mem ..) rfl rfl
    exact (clientHonest (identity ▸ corrupt)).elim
  · have corrupt := compromised before R[7].premises[1] (List.getElem_mem ..) rfl rfl
    exact (idpHonest (parts.1 ▸ corrupt)).elim

theorem sender (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {t σ}
    (σfire : FiringAt T tr t R[22] σ) {agent} (owner : Assigned tr agent (cls (σ ⟨"clientID",.fresh⟩)))
    (clientHonest : ¬ Comp (tr := tr) agent) (idpHonest : ¬ Comp (tr := tr) (cls (σ ⟨"IdP",.pub⟩))) :
    ∃ τ u, FiringAt T tr u R[26] τ ∧ cls (τ ⟨"C",.pub⟩) = agent ∧
      cls (τ ⟨"SP",.pub⟩) = cls (σ ⟨"SP",.pub⟩) ∧ cls (τ ⟨"IdP",.pub⟩) = cls (σ ⟨"IdP",.pub⟩) ∧
      cls (τ ⟨"tls_session_id_C_IdP_1",.fresh⟩) = cls (σ ⟨"client_ID_TLS_C_IdP",.fresh⟩) := by
  obtain ⟨ep,he,τ,u,lt,τfire,emitted⟩ := requestOrigin σfire R[22].premises[4] (List.getElem_mem ..) [σ ⟨"IdP",.pub⟩, σ ⟨"client_ID_TLS_C_IdP",.fresh⟩, .app "pair" [.pub "IAuthAndConsent".toUTF8, .app "pair" [σ ⟨"clientID",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [σ ⟨"clientSecret",.fresh⟩, σ ⟨"auth_session",.fresh⟩]]]]]] rfl
  change ep ∈ [(R[13],R[13].conclusions[0].args[0]), (R[19],R[19].conclusions[1].args[0]), (R[24],R[24].conclusions[1].args[0]), (R[25],R[25].conclusions[1].args[0]), (R[26],R[26].conclusions[1].args[0]), (R[27],R[27].conclusions[1].args[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · have body := subEq emitted [2] (x := τ ⟨"message",.msg⟩) (y := .app "pair" [.pub "IAuthAndConsent".toUTF8, .app "pair" [σ ⟨"clientID",.fresh⟩, .app "pair" [σ ⟨"SP",.pub⟩, .app "pair" [σ ⟨"IdP",.pub⟩, .app "pair" [σ ⟨"clientSecret",.fresh⟩, σ ⟨"auth_session",.fresh⟩]]]]]) rfl rfl
    obtain ⟨ρ,i,src,idp,secret⟩ := registration valid σfire owner clientHonest idpHonest
    obtain ⟨tag,fresh⟩ := src.sorted ⟨"clientSecret",.fresh⟩
    change ρ ⟨"clientSecret",.fresh⟩ = .fresh tag at fresh
    have good := protectedInput src valid (idp ▸ idpHonest) τfire R[13].premises[0] (List.getElem_mem ..) fresh
    have field := good (cls (τ ⟨"message",.msg⟩)) (List.mem_singleton_self _)
    rw [body] at field
    have bit := congrFun field [true,true,true,true,false]
    let g := guard (cls (ρ ⟨"IdP",.pub⟩))
    let ok := GuardedEnvelope.respects true tag g (E := E) (by decide +kernel)
    change ((GuardedEnvelope.model true tag g).onClass ok (cls (σ ⟨"clientSecret",.fresh⟩))).2 [] = false at bit
    rw [← secret,fresh] at bit
    change decide (tag = tag) = false at bit
    simp at bit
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
  · have idEq := subEq emitted [2,1,0] (x := τ ⟨"clientID",.fresh⟩) (y := σ ⟨"clientID",.fresh⟩) rfl rfl
    have reg := assigned τfire R[26].premises[1] (List.getElem_mem ..) rfl rfl
    change Assigned tr (cls (τ ⟨"C",.pub⟩)) (cls (τ ⟨"clientID",.fresh⟩)) at reg
    rw [idEq] at reg
    exact ⟨τ,u,τfire,sameAgent valid reg owner,subEq emitted [2,1,1,0] rfl rfl,
      subEq emitted [0] rfl rfl,subEq emitted [1] rfl rfl⟩
  · have field := subEq emitted [2, 0] (x := .app "pair" [.pub "Artifact".toUTF8, .app "pair" [τ ⟨"Agent",.pub⟩, τ ⟨"messageHandle",.fresh⟩]]) (y := .pub "IAuthAndConsent".toUTF8) rfl rfl
    have bad := congrArg (signingAlgebra.onClass respects) field
    change signingAlgebra.eval (.app "pair" [.pub "Artifact".toUTF8, .app "pair" [τ ⟨"Agent",.pub⟩, τ ⟨"messageHandle",.fresh⟩]]) = signingAlgebra.eval (.pub "IAuthAndConsent".toUTF8) at bad
    cases bad

end SAML_signed_norelaystate_weakid.Credentials
