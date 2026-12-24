import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.ReplayModel
import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.DaaQuoteNoBsnJoinCredentials
import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.DaaQuoteNoBsnJoinChallenges

namespace TPM_DAA_JoinQuote_with_fix_noBSN.JoinSecurity
open Tamarin.Semantics JoinBase
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

run_cmd DaaJoinAgreementCommands.conclude

end TPM_DAA_JoinQuote_with_fix_noBSN.JoinSecurity

namespace TPM_DAA_JoinQuote_with_fix_noBSN
open Tamarin.Semantics JoinBase JoinSecurity
set_option maxHeartbeats 15000000

theorem oracle_auth_non_injective_agreement_host_issuer_proof : oracle_auth_non_injective_agreement_host_issuer := by
  intro tr adm θ ht pke _ n _ t commit
  obtain ⟨ex,ok,rfl⟩ := adm.1
  let H : Run := ⟨ex.seq.length,ex,ok,adm,θ,ht⟩
  obtain ⟨i,σ,f,rfl,key,creds⟩ := hostCommit (H := H) (p := pke) (n := n) commit
  rcases joinAgreement H f with ⟨j,τ,_,issued,peer,agree⟩|reveal
  · have run := issuerEvent ok issued
    rw [peer,agree] at run
    change ex.trace.actionOccursAt ⟨"Running",false,[Q (lit "Issuer"),Q (ek (F σ "TPM_EK_Seed")),Q (item σ)]⟩ (tick j) at run
    rw [key,creds] at run
    exact .inl ⟨tick j,run⟩
  · exact .inr reveal

end TPM_DAA_JoinQuote_with_fix_noBSN
