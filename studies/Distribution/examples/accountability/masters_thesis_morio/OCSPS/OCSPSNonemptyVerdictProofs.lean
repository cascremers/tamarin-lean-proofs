import Distribution.examples.accountability.masters_thesis_morio.OCSPS.Theory
import Distribution.examples.accountability.masters_thesis_morio.OCSPS.OcspsRevokedResponse

namespace OCSPS
open Tamarin.Semantics Accountability
set_option maxHeartbeats 15000000

theorem acc_blamed_verif_nonempty_proof : acc_blamed_verif_nonempty := by
  apply acc_blamed_verif_nonempty.semantics_iff.mp
  intro tr adm θ ht x _ t htime c hc i j events absent
  obtain ⟨ex,ok,rfl⟩ := adm.1
  let ctx : Context ex := ⟨ok,adm,θ,ht⟩
  obtain ⟨ep,found,σ,u,made,_,same⟩ := Execution.fired_of_action (T := deep) ok events.1
  change ep ∈ [(ruleAt 35,act0 35),(ruleAt 40,act0 40)] at found
  rcases List.mem_cons.mp found with rfl|b
  · obtain ⟨bp,where_,τ,v,blame,_,_⟩ := Execution.fired_of_action (T := deep) ok events.2
    change bp ∈ [(ruleAt 39,act0 39)] at where_
    obtain rfl := List.mem_singleton.mp where_
    obtain ⟨k,ρ,_,good,_⟩ := CausalPredecessor.LocalStateHistory.earlier 33 35 [] ok made (.head _) (by decide +kernel)
    obtain ⟨l,χ,_,bad,_⟩ := CausalPredecessor.LocalStateHistory.earlier 34 39 [] ok blame (.head _) (by decide +kernel)
    exact distinctActions 33 34 good bad (by decide) (sameControl 33 34 ctx good bad (by decide +kernel) rfl (.head _) (.head _) rfl rfl rfl)
  · obtain rfl := List.mem_singleton.mp b
    have stamp : Q (F σ "t.2") = Q t := congrArg (field 0) same
    have cert : Q (V σ "cert.2") = Q c := congrArg (field 1) same
    obtain ⟨v,τ,_,blame,carry⟩ := CausalPredecessor.LocalStateHistory.earlier 39 40 [mv "cert.2",fv "t.2"] ok made (.head _) (by decide +kernel)
    obtain ⟨m,ρ,_,read,key,revoked,time⟩ := readAtVerdict true ctx blame
    obtain ⟨s,hs,a,b,l,secret,leak,clock,before⟩ := evidenceOfRevoked ctx read revoked
    rw [key,show Q (V τ "cert.2") = Q (V σ "cert.2") from carry _ (.head _),cert] at secret
    rw [time,show Q (F τ "t.2") = Q (F σ "t.2") from carry _ (.tail _ (.head _)),stamp] at clock
    exact absent ⟨c,hc,s,hs,t,htime,i,a,b,l,⟨⟨⟨events.1,secret⟩,leak⟩,clock⟩,before⟩

end OCSPS
