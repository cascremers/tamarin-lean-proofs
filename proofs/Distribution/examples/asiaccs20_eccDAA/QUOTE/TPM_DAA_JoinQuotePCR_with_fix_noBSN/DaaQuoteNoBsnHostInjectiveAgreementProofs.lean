import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.ReplayModel
import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.DaaQuoteNoBsnHostAgreementProofs
import Distribution.examples.asiaccs20_eccDAA.Shared.DaaJoinInjectivityCommands

namespace TPM_DAA_JoinQuote_with_fix_noBSN.JoinSecurity
open Tamarin.Semantics JoinBase
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

run_cmd DaaJoinAgreementCommands.injectivity .quote

end TPM_DAA_JoinQuote_with_fix_noBSN.JoinSecurity

namespace TPM_DAA_JoinQuote_with_fix_noBSN
open Tamarin.Semantics JoinBase JoinSecurity
set_option maxHeartbeats 15000000

theorem oracle_auth_injective_agreement_host_issuer_proof : oracle_auth_injective_agreement_host_issuer := by
  intro tr adm θ ht pke _ n _ t commit
  obtain ⟨ex,ok,rfl⟩ := adm.1
  let H : Run := ⟨ex.seq.length,ex,ok,adm,θ,ht⟩
  obtain ⟨i,σ,f,rfl,key,creds⟩ := hostCommit (H := H) (p := pke) (n := n) commit
  by_cases exc : Excused ex (tick i)
  · exact .inr exc
  have hidden : ∀ t, ¬ Act ex "KeyReveal" [lit "Issuer_KeyReveal",lit "Issuer"] t := by
    intro t reveal
    exact exc ⟨_,.pub _,_,.pub _,t,reveal,(f.firingAt ok).action R[27].actions[11] (List.getElem_mem ..)⟩
  rcases joinAgreement H f with ⟨j,τ,lt,issued,peer,agree⟩|reveal
  · have run := issuerEvent ok issued
    rw [peer,agree] at run
    change ex.trace.actionOccursAt ⟨"Running",false,[Q (lit "Issuer"),Q (ek (F σ "TPM_EK_Seed")),Q (item σ)]⟩ (tick j) at run
    rw [key,creds] at run
    refine .inl ⟨tick j,run,by change tick j < tick i; exact_mod_cast Nat.add_lt_add_right lt 1,?_⟩
    rintro ⟨p,_,u,other,diff⟩
    obtain ⟨k,χ,g,rfl,_,value⟩ := hostCommit (H := H) (p := p) (n := n) other
    have same := sameJoin (H := H) f g (by
      have eq := congrArg view (creds.trans value.symm)
      have stable (ρ : GS) : view (Q (item ρ)) = item ρ :=
        congrArg view (reify ((R[27].actions[5].inst E ρ).args.getD 2 (Q (lit "missing"))))
      exact (stable σ).symm.trans (eq.trans (stable χ))) hidden
    exact diff (congrArg tick same.symm)
  · exact .inr reveal

end TPM_DAA_JoinQuote_with_fix_noBSN
