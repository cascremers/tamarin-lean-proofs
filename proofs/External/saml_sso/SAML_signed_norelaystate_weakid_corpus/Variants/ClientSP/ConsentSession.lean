import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.ConsentAuthentication
import External.saml_sso.Shared.RedirectSession

namespace SAML_signed_norelaystate_weakid.Credentials
open Tamarin.Semantics GroundExecution Envelope TLS Identity
variable {tr : Trace FV PV E}

/-- A redirect on the authenticated consent session retains that browser's
original service provider and its TLS peer. -/
theorem redirectParticipantsOnSession (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {t σ u τ}
    (σfire : FiringAt T tr t R[27] σ) (τfire : FiringAt T tr u R[26] τ)
    (same : cls (σ ⟨"tls_session_id_C_IdP",.fresh⟩) = cls (τ ⟨"tls_session_id_C_IdP_1",.fresh⟩)) :
    cls (σ ⟨"C",.pub⟩) = cls (τ ⟨"C",.pub⟩) ∧ cls (σ ⟨"SP",.pub⟩) = cls (τ ⟨"SP",.pub⟩) ∧ cls (σ ⟨"IdP",.pub⟩) = cls (τ ⟨"IdP",.pub⟩) := by
  obtain ⟨ep,he,w,wTime,wLt,wfire,wEq⟩ := σfire.origin R[27].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[26],R[26].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  replace wEq := congrArg (fun f : GFact FV PV E => f.args) wEq
  change [cls (w ⟨"C",.pub⟩),cls (w ⟨"SP",.pub⟩),cls (w ⟨"IdP",.pub⟩),cls (w ⟨"client_session_id",.fresh⟩),cls (w ⟨"tls_session_id_C_IdP_1",.fresh⟩)] = [cls (σ ⟨"C",.pub⟩),cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩),cls (σ ⟨"client_session_id",.fresh⟩),cls (σ ⟨"tls_session_id_C_IdP",.fresh⟩)] at wEq
  simp only [List.cons.injEq,and_true] at wEq
  have a := client wfire R[26].premises[4] (List.getElem_mem ..) rfl rfl
  have b := client τfire R[26].premises[4] (List.getElem_mem ..) rfl rfl
  change Start (tr := tr) (cls (w ⟨"C",.pub⟩)) (cls (w ⟨"IdP",.pub⟩)) (cls (w ⟨"tls_session_id_C_IdP_1",.fresh⟩)) at a
  rw [wEq.2.2.2.2,same] at a
  have parties := endpoints valid a b
  have one := RedirectSession.requestsOnSameSession valid
    (a := R[26].actions[0].args[0].inst w) (b := R[26].actions[0].args[0].inst τ)
    (wfire.action R[26].actions[0] (List.getElem_mem ..)) (τfire.action R[26].actions[0] (List.getElem_mem ..))
    rfl rfl (wEq.2.2.2.2.trans same)
  obtain rfl := one
  have matching := Theory.sameTimeAction valid "Https_Request" (by decide +kernel) rfl rfl
    (wfire.action R[26].actions[0] (List.getElem_mem ..)) (τfire.action R[26].actions[0] (List.getElem_mem ..))
  have packet := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) matching)
  have sp := subEq packet [2,1,1,0] (x := w ⟨"SP",.pub⟩) (y := τ ⟨"SP",.pub⟩) rfl rfl
  exact ⟨wEq.1.symm.trans parties.1,wEq.2.1.symm.trans sp,wEq.2.2.1.symm.trans parties.2⟩

theorem redirectParticipants (adm : T.IsAdmissibleTrace tr) {t σ u τ}
    (σfire : FiringAt T tr t R[27] σ) (τfire : FiringAt T tr u R[26] τ)
    (same : cls (σ ⟨"tls_session_id_C_IdP",.fresh⟩) = cls (τ ⟨"tls_session_id_C_IdP_1",.fresh⟩)) :
    cls (σ ⟨"C",.pub⟩) = cls (τ ⟨"C",.pub⟩) ∧ cls (σ ⟨"SP",.pub⟩) = cls (τ ⟨"SP",.pub⟩) ∧ cls (σ ⟨"IdP",.pub⟩) = cls (τ ⟨"IdP",.pub⟩) :=
  redirectParticipantsOnSession adm.1 σfire τfire same

end SAML_signed_norelaystate_weakid.Credentials
