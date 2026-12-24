import Distribution.examples.asiaccs20_eccDAA.Shared.DaaCertifyIssuerAgreement

namespace TPM_DAA_JoinCertify_with_fix_noBSN.JoinSecurity
open Tamarin.Semantics Unforgeable
noncomputable section
set_option maxHeartbeats 15000000

abbrev col (i : Nat) (f : GFact FV PV E) := f.args.getD i (Q (lit "missing"))

theorem normalized {ex name i xs} (h : ex.trace.actionOccursAt (⟨name,false,xs⟩ : GFact FV PV E) i) :
    Act ex name (xs.map view) i := by
  have eq : (xs.map view).map Q = xs := by
    clear h; induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.map_cons,reify,ih]
  change ex.trace.actionOccursAt ⟨name,false,(xs.map view).map Q⟩ i
  rw [eq]; exact h

theorem hostCommit {H : Run} {p n t} (seen : Act H.ex "Commit" [p,lit "Issuer",n] t) :
    ∃ i σ, Fire H.ex i R[27] σ ∧ t = tick i ∧ Q (ek (F σ "TPM_EK_Seed")) = Q p ∧ Q (item σ) = Q n := by
  obtain ⟨ep,found,σ,i,f,time,same⟩ := Execution.fired_of_action (T := deep) H.valid seen
  change ep ∈ [(R[24],R[24].actions[2]),(R[27],R[27].actions[5])] at found
  rcases List.mem_cons.mp found with rfl|b
  · have eq : ek (X σ "TPM_EK_Seed") = lit "Issuer" := congrArg (fun g => view (col 1 g)) same
    contradiction
  · obtain rfl := List.mem_singleton.mp b
    have key : (R[27].actions[5].inst E σ).args.getD 0 (Q (lit "missing")) = Q p := congrArg (col 0) same
    have creds : (R[27].actions[5].inst E σ).args.getD 2 (Q (lit "missing")) = Q n := congrArg (col 2) same
    exact ⟨i,σ,f,time,(reify _).trans key,(reify _).trans creds⟩

theorem issuerEvent {ex j τ} (ok : Valid ex) (issued : Fire ex j R[24] τ) :
    Act ex "Running" [lit "Issuer",ek (X τ "TPM_EK_Seed"),credential (issuedA τ) (issuedB τ) (issuedC τ) (issuedD τ)] (tick j) :=
  normalized (xs := (R[24].actions[3].inst E τ).args) ((issued.firingAt ok).action R[24].actions[3] (List.getElem_mem ..))

end
end TPM_DAA_JoinCertify_with_fix_noBSN.JoinSecurity
