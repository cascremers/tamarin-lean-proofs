import External.saml_sso.Shared.ServiceProviderSession

open SAML_signed_norelaystate_weakid

namespace SAML_signed_norelaystate_weakid_SPIdP.sec_SP_IdP_Assertion_Secrecy
open Tamarin.Semantics GroundExecution Envelope TLS

theorem proof : SAML_signed_norelaystate_weakid_SPIdP.sec_SP_IdP_Assertion_Secrecy := by
  intro tr adm θ _ sp _ idp built secret _ i seen
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[20],R[20].actions[2])] at he
  obtain rfl := List.mem_singleton.mp he
  have args := congrArg (fun f : GFact FV PV E => f.args) eq
  change [cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"IdP",.pub⟩),cls (σ ⟨"assertion_secret",.fresh⟩)] =
    [cls sp,cls idp,cls secret] at args
  simp only [List.cons.injEq,and_true] at args
  by_cases corrupt : Comp (tr := tr) (cls (σ ⟨"IdP",.pub⟩))
  · obtain ⟨u,leak⟩ := corrupt
    rw [args.2.1] at leak
    obtain ⟨v,reg⟩ := (ServiceProviderSession.session (SamlClientSP.ofSPIdP adm) fire).1
    rw [args.1,args.2.1] at reg
    exact Or.inr ⟨idp,built,u,v,leak,reg⟩
  · apply Or.inl
    rintro ⟨u,known⟩
    change tr.actionOccursAt (row "K" [cls secret]) u at known
    rw [← args.2.2] at known
    exact ServiceProviderSession.assertion (SamlClientSP.ofSPIdP adm) fire corrupt known

#tamarin_check_axioms proof
end SAML_signed_norelaystate_weakid_SPIdP.sec_SP_IdP_Assertion_Secrecy
