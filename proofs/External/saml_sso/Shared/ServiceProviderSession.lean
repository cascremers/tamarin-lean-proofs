import External.saml_sso.Shared.AssertionSecrecy
import External.saml_sso.Shared.Agreement
import External.saml_sso.Shared.ClientRegistration
import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.helper_Either_Honest_or_Compromised_SP

namespace SAML_signed_norelaystate_weakid.ServiceProviderSession
open Tamarin.Semantics GroundExecution Envelope TLS ClientRegistration
variable {tr : Trace FV PV E}

/-- The completing provider registered at the designated IdP, initialized its
own role, and initiated the TLS session that carries the artifact response. -/
theorem session (adm : SamlClientSP.commonTheory.IsAdmissibleTrace tr) {t σ} (fire : FiringAt T tr t R[20] σ) :
    Registered tr (cls (σ ⟨"SP",.pub⟩)) (cls (σ ⟨"IdP",.pub⟩)) ∧
    ¬ Comp (tr := tr) (cls (σ ⟨"SP",.pub⟩)) ∧
    Start (tr := tr) (cls (σ ⟨"SP",.pub⟩)) (cls (σ ⟨"IdP",.pub⟩)) (cls (σ ⟨"client_ID_TLS_SP_IdP",.fresh⟩)) := by
  obtain ⟨ep,he,w,u,_,before,eq⟩ := fire.origin R[20].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[19],R[19].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have sp := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  have idp := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) eq)
  have tls := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[6]?) eq)
  change cls (w ⟨"SP",.pub⟩) = cls (σ ⟨"SP",.pub⟩) at sp
  change cls (w ⟨"IdP",.pub⟩) = cls (σ ⟨"IdP",.pub⟩) at idp
  change cls (w ⟨"client_ID_TLS_SP_IdP",.fresh⟩) = cls (σ ⟨"client_ID_TLS_SP_IdP",.fresh⟩) at tls
  have started := client before R[19].premises[6] (List.getElem_mem ..) rfl rfl
  change Start (tr := tr) (cls (w ⟨"SP",.pub⟩)) (cls (w ⟨"IdP",.pub⟩)) (cls (w ⟨"client_ID_TLS_SP_IdP",.fresh⟩)) at started
  obtain ⟨xp,hx,x,v,_,request,state⟩ := before.origin R[19].premises[0] (List.getElem_mem ..)
  change xp ∈ [(R[18],R[18].conclusions[0])] at hx
  obtain rfl := List.mem_singleton.mp hx
  have sp' := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) state)
  have idp' := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) state)
  change cls (x ⟨"SP",.pub⟩) = cls (w ⟨"SP",.pub⟩) at sp'
  change cls (x ⟨"IdP",.pub⟩) = cls (w ⟨"IdP",.pub⟩) at idp'
  have registered := registration request
  rw [sp',idp',sp,idp] at registered
  refine ⟨registered,?_,by simpa only [sp,idp,tls] using started⟩
  obtain ⟨yp,hy,y,j,_,init,role⟩ := request.origin R[18].premises[0] (List.getElem_mem ..)
  change yp ∈ [(R[2],R[2].conclusions[0])] at hy
  obtain rfl := List.mem_singleton.mp hy
  have owner := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) role)
  change cls (y ⟨"SP",.pub⟩) = cls (x ⟨"SP",.pub⟩) at owner
  have event := init.action R[2].actions[0] (List.getElem_mem ..)
  change tr.actionOccursAt (row "Initialize_SP" [cls (y ⟨"SP",.pub⟩)]) j at event
  rw [owner,sp',sp] at event
  intro ⟨v,leak⟩
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  exact SAML_signed_norelaystate_weakid_ClientSP.helper_Either_Honest_or_Compromised_SP.proof tr adm θ b.sorted (σ ⟨"SP",.pub⟩)
    (T.built_term (by intro h; contradiction) fire.sorted (.var ⟨"SP",.pub⟩) (by decide)) v j ⟨leak,event⟩

theorem assertion (adm : SamlClientSP.commonTheory.IsAdmissibleTrace tr) {t σ} (fire : FiringAt T tr t R[20] σ)
    (honest : ¬ Comp (tr := tr) (cls (σ ⟨"IdP",.pub⟩))) {u} :
    ¬ tr.actionOccursAt (row "K" [cls (σ ⟨"assertion_secret",.fresh⟩)]) u := by
  rcases Agreement.artifactResponse adm.1 fire with leaked | ⟨ρ,i,_,issued,_,_,_,_,_,tls,sec⟩
  · exact (honest leaked).elim
  obtain ⟨_,honestSP,start⟩ := session adm fire
  rw [← tls] at start
  rw [← sec]
  exact AssertionChannel.secretOnSession adm.1 issued honestSP start

end SAML_signed_norelaystate_weakid.ServiceProviderSession
