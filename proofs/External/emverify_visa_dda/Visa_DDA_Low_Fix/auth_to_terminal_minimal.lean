import External.emverify_visa_dda.Visa_DDA_Low_Fix.Correspondence

namespace Visa_DDA_Low_Fix.auth_to_terminal_minimal
open Tamarin.Semantics CorpusLarge.Visa SigningRegistration TerminalAgreement Correspondence

theorem proof : Visa_DDA_Low_Fix.auth_to_terminal_minimal := by
  intro tr adm θ _ terminal _ peer _ role _ data _ i h
  obtain ⟨_,commit⟩ := h
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases disclosure : Disclosed ex i
  · exact Or.inr disclosure
  · obtain ⟨j,running,_⟩ := terminalAgreement adm valid commit disclosure
    exact Or.inl ⟨j,running⟩

#tamarin_check_axioms proof
end Visa_DDA_Low_Fix.auth_to_terminal_minimal
