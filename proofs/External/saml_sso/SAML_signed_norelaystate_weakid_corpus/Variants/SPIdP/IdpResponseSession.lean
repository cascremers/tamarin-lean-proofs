import TamarinDyLean.ProtocolProofs.ActionArguments
import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.SPIdP.ResolutionPrivacy
import External.saml_sso.Shared.AssertionSecrecy
import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.helper_Either_Honest_or_Compromised_IdP

namespace SAML_signed_norelaystate_weakid.IdpResponseSession
open Tamarin.Semantics GroundExecution Envelope TLS SigningKeys ResolutionPrivacy
variable {tr : Trace FV PV E}
set_option maxRecDepth 8192

private theorem idpHonest (adm : SamlClientSP.commonTheory.IsAdmissibleTrace tr) {t σ} (fire : FiringAt T tr t R[23] σ) :
    ¬ Comp (tr := tr) (cls (σ ⟨"IdP",.pub⟩)) := by
  obtain ⟨ep,mem,w,wt,_,wfire,eq⟩ := fire.origin R[23].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[22],R[22].conclusions[0])] at mem
  obtain rfl := List.mem_singleton.mp mem
  have wId := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  change cls (w ⟨"IdP",.pub⟩) = cls (σ ⟨"IdP",.pub⟩) at wId
  obtain ⟨ep,mem,x,xt,_,xfire,eq⟩ := wfire.origin R[22].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[21],R[21].conclusions[0])] at mem
  obtain rfl := List.mem_singleton.mp mem
  have xId := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  change cls (x ⟨"IdP",.pub⟩) = cls (w ⟨"IdP",.pub⟩) at xId
  obtain ⟨ep,mem,y,yt,_,yfire,eq⟩ := xfire.origin R[21].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[3],R[3].conclusions[0])] at mem
  obtain rfl := List.mem_singleton.mp mem
  have yId := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  change cls (y ⟨"IdP",.pub⟩) = cls (x ⟨"IdP",.pub⟩) at yId
  have initialized := yfire.action R[3].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "Initialize_IdP" [cls (y ⟨"IdP",.pub⟩)]) yt at initialized
  rw [yId,xId,wId] at initialized
  intro ⟨v,leak⟩
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  exact SAML_signed_norelaystate_weakid_ClientSP.helper_Either_Honest_or_Compromised_IdP.proof tr adm θ b.sorted (σ ⟨"IdP",.pub⟩)
    (T.built_term (by intro h; contradiction) fire.sorted (.var ⟨"IdP",.pub⟩) (by decide)) v yt ⟨leak,initialized⟩

theorem sender (adm : SamlClientSP.commonTheory.IsAdmissibleTrace tr) {t σ} (fire : FiringAt T tr t R[23] σ)
    (honest : ¬ Comp (tr := tr) (cls (σ ⟨"SP",.pub⟩))) :
    Start (tr := tr) (cls (σ ⟨"SP",.pub⟩)) (cls (σ ⟨"IdP",.pub⟩)) (cls (σ ⟨"client_ID_TLS_SP_IdP",.fresh⟩)) := by
  let req := body (σ ⟨"id_artifactresolve",.fresh⟩) (σ ⟨"SP",.pub⟩) (σ ⟨"IdP",.pub⟩) (σ ⟨"messageHandle",.fresh⟩)
  let k := σ ⟨"ltkSP",.fresh⟩
  let packet := pair req (.app "sign" [req,k])
  obtain ⟨ep,he,τ,u,lt,τfire,emitted⟩ := requestOrigin fire R[23].premises[5] (List.getElem_mem ..)
    [σ ⟨"IdP",.pub⟩,σ ⟨"client_ID_TLS_SP_IdP",.fresh⟩,packet] rfl
  change ep ∈ [requestSites[0],requestSites[1],requestSites[2],requestSites[3],requestSites[4],requestSites[5]] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · have key := issued fire R[23].premises[1] (List.getElem_mem ..) rfl rfl
    have clean := privateInput adm.1 (σ ⟨"id_artifactresolve",.fresh⟩) (σ ⟨"SP",.pub⟩)
      (σ ⟨"IdP",.pub⟩) (σ ⟨"messageHandle",.fresh⟩) (cls k) key honest (idpHonest adm fire)
      τfire R[13].premises[0] (List.getElem_mem ..)
    let mark := SignatureOccurrence.exactPair (cls req) (cls k)
    have ok := SignatureOccurrence.respects mark (by decide +kernel)
    have eq := subEq emitted [2] (x := τ ⟨"message",.msg⟩) (y := packet) rfl rfl
    have safe := clean _ (List.mem_singleton_self _)
    change ((SignatureOccurrence.model mark).onClass ok (cls (τ ⟨"message",.msg⟩))).2 = Exposure.clear at safe
    rw [eq] at safe
    have bit := congrFun safe [true]
    classical
    change decide (((SignatureOccurrence.model mark).eval req).1 = cls req ∧
      ((SignatureOccurrence.model mark).eval k).1 = cls k) = false at bit
    simp only [SignatureOccurrence.payload,decide_true] at bit
    contradiction
  · have sp := subEq emitted [2,0,1,1,0] (x := τ ⟨"SP",.pub⟩) (y := σ ⟨"SP",.pub⟩) rfl rfl
    have idp := subEq emitted [0] (x := τ ⟨"IdP",.pub⟩) (y := σ ⟨"IdP",.pub⟩) rfl rfl
    have tls := subEq emitted [1] (x := τ ⟨"client_ID_TLS_SP_IdP",.fresh⟩)
      (y := σ ⟨"client_ID_TLS_SP_IdP",.fresh⟩) rfl rfl
    rw [← sp,← idp,← tls]
    exact client τfire R[19].premises[6] (List.getElem_mem ..) rfl rfl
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

end SAML_signed_norelaystate_weakid.IdpResponseSession
