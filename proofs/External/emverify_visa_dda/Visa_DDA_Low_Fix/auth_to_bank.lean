import External.emverify_visa_dda.Visa_DDA_Low_Fix.BankUniqueness

namespace Visa_DDA_Low_Fix.auth_to_bank
open Tamarin.Semantics CorpusLarge.Visa SigningRegistration TerminalAgreement

theorem proof : Visa_DDA_Low_Fix.auth_to_bank := by
  intro tr adm θ _ bank _ peer _ role _ data _ i commit
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases disclosure : Disclosed ex i
  · exact Or.inr disclosure
  · refine Or.inl ⟨BankAgreement.agreement adm valid commit disclosure,?_⟩
    rintro ⟨a,_,b,_,j,other,different⟩
    exact different (BankUniqueness.unique valid other commit)

#tamarin_check_axioms proof
end Visa_DDA_Low_Fix.auth_to_bank
