import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.ReplayModel
import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.DaaQuoteNoBsnHostAgreementProofs

namespace TPM_DAA_JoinQuote_with_fix_noBSN

theorem oracle_auth_weak_agreement_host_proof : oracle_auth_weak_agreement_host := by
  intro tr adm θ ht tpm _ host _ key hk n hn i events
  rcases oracle_auth_non_injective_agreement_host_issuer_proof tr adm θ ht key hk n hn i events.1 with ⟨j,running⟩|reveal
  · exact .inl ⟨n,hn,j,running⟩
  · exact .inr reveal

end TPM_DAA_JoinQuote_with_fix_noBSN
