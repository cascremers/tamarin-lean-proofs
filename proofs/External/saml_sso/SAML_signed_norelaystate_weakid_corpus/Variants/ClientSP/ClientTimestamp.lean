import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.ResourceTimestamp
import External.saml_sso.Shared.Resource

namespace SAML_signed_norelaystate_weakid.Resource
open Tamarin.Semantics GroundExecution Envelope TLS

theorem clientTimestamp {tr : Trace FV PV E} (adm : SamlClientSP.commonTheory.IsAdmissibleTrace tr)
    {t σ} (fire : FiringAt T tr t R[28] σ) (honest : ¬ Comp (tr := tr) (cls (σ ⟨"SP",.pub⟩))) {u} :
    ¬ tr.actionOccursAt (row "K" [cls (σ ⟨"ts_res",.fresh⟩)]) u := by
  obtain corrupt | ⟨ρ,_,_,response,_,session,_,_,timestamp⟩ := resourceResponse adm.1 fire
  · exact (honest corrupt).elim
  obtain ⟨ep,he,τ,_,_,redirect,eq⟩ := fire.origin R[28].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[27],R[27].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have tls := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq)
  change cls (τ ⟨"tls_session_id_C_SP",.fresh⟩) = cls (σ ⟨"tls_session_id_C_SP",.fresh⟩) at tls
  have start := client redirect R[27].premises[2] (List.getElem_mem ..) rfl rfl
  change Start (tr := tr) (cls (τ ⟨"C",.pub⟩)) (cls (τ ⟨"SP",.pub⟩)) (cls (τ ⟨"tls_session_id_C_SP",.fresh⟩)) at start
  rw [tls,← session] at start
  rw [← timestamp]
  exact ResourceChannel.secretOnSession adm.1 response (redirectHonest adm redirect) start

end SAML_signed_norelaystate_weakid.Resource
