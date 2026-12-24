import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.ReplayModel
import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.DaaQuoteNoBsnCredentialPrivacy

namespace TPM_DAA_JoinQuote_with_fix_noBSN.CredentialPrivacy
open Tamarin.Semantics JoinBase JoinSecurity
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

run_cmd DaaJoinAgreementCommands.Privacy.preservation .quote

end TPM_DAA_JoinQuote_with_fix_noBSN.CredentialPrivacy

namespace TPM_DAA_JoinQuote_with_fix_noBSN
open Tamarin.Semantics JoinBase JoinSecurity
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

/-- The issued point cannot enter public knowledge while the issuer and the platform
named by the host's secrecy claim retain their keys. -/
theorem oracle_auth_secrecy_cre_proof : oracle_auth_secrecy_cre := by
  intro tr adm θ ht pke _ cred _ t claim
  obtain ⟨ex,ok,rfl⟩ := adm.1
  let H : Run := ⟨ex.seq.length,ex,ok,adm,θ,ht⟩
  obtain ⟨ep,origin,σ,i,f,rfl,same⟩ := Execution.fired_of_action (T := deep) ok claim
  change ep ∈ [(R[27],R[27].actions[7])] at origin
  obtain rfl := List.mem_singleton.mp origin
  by_cases exc : Excused ex (tick i)
  · exact .inr exc
  apply Or.inl
  rintro ⟨k,known⟩
  rcases joinAgreement H f with ⟨j,τ,_,issued,peer,creds⟩ | reveal
  · obtain ⟨device,_⟩ := platformPremises H f R[27].premises[2] (List.getElem_mem ..)
    obtain ⟨d,π,registered,_,ekEq⟩ := device
    obtain ⟨r,hr⟩ := allocation issued "r"
    obtain ⟨s,hs⟩ := allocation issued "s_2"
    obtain ⟨key,hk⟩ := allocation issued "K_2"
    obtain ⟨seed,he⟩ := allocation registered "TPM_EK_Seed"
    let S : CredentialPrivacy.Session := ⟨H,⟨r,s,key,seed⟩,i,σ,f,exc,j,τ,issued,creds,peer,d,π,registered,ekEq,hr,hs,hk,he⟩
    have observed := Execution.valid_action_invariant (T := deep) ok (CredentialPrivacy.Good S.s)
      (fun step mem => CredentialPrivacy.preserves S mem step) known
    have message : item σ = view (Q cred) := congrArg (fun p => view (col 2 p)) same
    change CredentialPrivacy.Safe S.s (view (Q cred)) at observed
    rw [← message,← creds] at observed
    exact observed.1 rfl hr
  · exact exc reveal

end TPM_DAA_JoinQuote_with_fix_noBSN
