import External.emverify_visa_dda.Visa_DDA_Low_Fix.DeclineChecks

namespace Visa_DDA_Low_Fix.bank_accepts
open Tamarin.Semantics CorpusLarge.Visa SigningRegistration TerminalAgreement

theorem proof : Visa_DDA_Low_Fix.bank_accepts := by
  intro tr adm θ _ tx _ i accepted
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases disclosure : Disclosed ex i
  · exact Or.inr disclosure
  · apply Or.inl
    rintro ⟨j,rejected⟩
    exact DeclineChecks.declined adm valid rejected (DeclineChecks.accepted adm valid accepted disclosure)

#tamarin_check_axioms proof
end Visa_DDA_Low_Fix.bank_accepts
