import External.saml_sso.SAML_signed_norelaystate_weakid_corpus.Variants.ClientSP.RegisteredResourceSecrecy

open SAML_signed_norelaystate_weakid

namespace SAML_signed_norelaystate_weakid_ClientSP.sec_Client_Registered_Resource_Secrecy
open Tamarin.Semantics GroundExecution Envelope TLS

theorem proof : SAML_signed_norelaystate_weakid_ClientSP.sec_Client_Registered_Resource_Secrecy := by
  intro tr adm θ _ client _ sp _ url _ res _ id _ i seen
  obtain ⟨ep,he,σ,fire,eq⟩ := T.firing_of_action adm.1 seen
  change ep ∈ [(R[8],R[8].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args := congrArg (fun f : GFact FV PV E => f.args) eq
  change [cls (σ ⟨"C",.pub⟩),cls (σ ⟨"SP",.pub⟩),cls (σ ⟨"clientID",.fresh⟩),
    cls (σ ⟨"res",.fresh⟩),cls (σ ⟨"url",.pub⟩)] = [cls client,cls sp,cls id,cls res,cls url] at args
  simp only [List.cons.injEq,and_true] at args
  by_cases bad : RegisteredResource.CorruptRegistrar tr (cls (σ ⟨"SP",.pub⟩))
  · obtain ⟨idp,⟨u,corrupt⟩,v,registered⟩ := bad
    rw [args.2.1] at registered
    exact .inr ⟨idp.term,idp.built,u,v,corrupt,registered⟩
  · apply Or.inl (Or.inl ?_)
    rintro ⟨u,known⟩
    change tr.actionOccursAt (row "K" [cls res]) u at known
    rw [← args.2.2.2.1] at known
    exact RegisteredResource.secret adm fire bad known

#tamarin_check_axioms proof
end SAML_signed_norelaystate_weakid_ClientSP.sec_Client_Registered_Resource_Secrecy
