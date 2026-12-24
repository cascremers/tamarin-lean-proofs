import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.SPIdP.IdpResponseSession

open SAML_signed_norelaystate_weakid

namespace SAML_signed_norelaystate_weakid_SPIdP.sec_IdP_SP_Assertion_Secrecy
open Tamarin.Semantics GroundExecution Envelope TLS

theorem proof : SAML_signed_norelaystate_weakid_SPIdP.sec_IdP_SP_Assertion_Secrecy := by
  intro tr adm θ _ sp _ idp _ secret _ i seen
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[23],R[23].actions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have args := congrArg (fun f : GFact FV PV E => f.args) eq
  change [cls (σ ⟨"IdP",.pub⟩),cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"assertion_secret",.fresh⟩)] =
    [cls idp,cls sp,cls secret] at args
  simp only [List.cons.injEq,and_true] at args
  by_cases corrupt : Comp (tr := tr) (cls (σ ⟨"SP",.pub⟩))
  · obtain ⟨u,leak⟩ := corrupt
    rw [args.2.1] at leak
    exact Or.inr ⟨u,leak⟩
  · apply Or.inl
    rintro ⟨u,known⟩
    change tr.actionOccursAt (row "K" [cls secret]) u at known
    rw [← args.2.2] at known
    exact AssertionChannel.secretOnSession adm.1 fire corrupt (IdpResponseSession.sender (SamlClientSP.ofSPIdP adm) fire corrupt) known

#tamarin_check_axioms proof
end SAML_signed_norelaystate_weakid_SPIdP.sec_IdP_SP_Assertion_Secrecy
