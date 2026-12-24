import Distribution.examples.asiaccs20_eccDAA.CERTIFY.TPM_DAA_JoinCertify_with_fix_noBSN.ReplayModel
import Distribution.examples.asiaccs20_eccDAA.CERTIFY.TPM_DAA_JoinCertify_with_fix_noBSN.DaaCertifyNoBsnIssuerPresence
import TamarinDyLean.ProtocolProofs.RuleOccurrence

namespace TPM_DAA_JoinCertify_with_fix_noBSN
open Tamarin.Semantics Unforgeable IssuerPresence

/-- Acceptance of the credential requires issuer participation or disclosure of its key. -/
theorem oracle_auth_aliveness_host_proof : oracle_auth_aliveness_host := by
  intro tr adm θ ht pke _ msg _ i commit
  obtain ⟨ex,valid,rfl⟩ := adm.1
  by_cases alive : ∃ t, Act ex "Alive" [lit "Issuer"] t
  · exact .inl alive
  by_cases reveal : ∃ t, Act ex "KeyReveal" [lit "Issuer_KeyReveal",lit "Issuer"] t
  · obtain ⟨t,seen⟩ := reveal
    obtain ⟨ep,mem,σ,step,_⟩ := Theory.emitter_of_occurs adm.1 commit
    have honest : (deep.emitters "Commit").all (fun e =>
      decide (⟨"Honest",false,[.pub "Issuer"]⟩ ∈ e.1.actions)) = true := by decide +kernel
    exact .inr ⟨lit "Issuer_KeyReveal",.pub _,lit "Issuer",.pub _,t,seen,
      step.together _ (of_decide_eq_true (List.all_eq_true.mp honest ep mem))⟩
  let H : History := ⟨ex,valid,adm,θ,ht,fun t h => alive ⟨t,h⟩,fun t h => reveal ⟨t,h⟩⟩
  exact False.elim (Execution.valid_action_invariant (T := deep) valid (Holds H)
    (fun f mem => IssuerPresence.preserves H mem f) commit)

end TPM_DAA_JoinCertify_with_fix_noBSN
