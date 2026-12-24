import External.emverify_visa_dda.Visa_DDA_Low_Fix.TerminalUniqueness

namespace Visa_DDA_Low_Fix.auth_to_terminal
open Tamarin.Semantics CorpusLarge.Visa SigningRegistration TerminalAgreement Correspondence

theorem proof : Visa_DDA_Low_Fix.auth_to_terminal := by
  intro tr adm θ _ terminal _ peer _ role _ data _ i commit
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases disclosure : Disclosed ex i
  · exact Or.inr disclosure
  · refine Or.inl ⟨terminalAgreement adm valid commit disclosure,?_⟩
    rintro ⟨a,_,b,_,j,other,different⟩
    exact different (TerminalUniqueness.unique valid other commit)

#tamarin_check_axioms proof
end Visa_DDA_Low_Fix.auth_to_terminal
