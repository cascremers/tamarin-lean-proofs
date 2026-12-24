import Distribution.examples.accountability.masters_thesis_morio.OCSPS.Theory
import Distribution.examples.accountability.masters_thesis_morio.OCSPS.OcspsJudgmentHistory

namespace OCSPS
open Tamarin.Semantics Accountability
set_option maxHeartbeats 15000000

theorem acc_verif_empty_proof : acc_verif_empty := by
  apply acc_verif_empty.semantics_iff.mp
  intro tr adm θ ht empty violation
  obtain ⟨c,hc,s,_,t,htime,i,j,k,l,⟨⟨⟨judged,_⟩,leak⟩,time⟩,earlier⟩ := violation
  obtain ⟨ex,ok,rfl⟩ := adm.1
  let ctx : Context ex := ⟨ok,adm,θ,ht⟩
  obtain ⟨ep,found,σ,u,made,_,same⟩ := Execution.fired_of_action (T := deep) ok judged
  change ep ∈ [(ruleAt 35,act0 35),(ruleAt 40,act0 40)] at found
  rcases List.mem_cons.mp found with rfl|b
  · have stamp : Q (F σ "t.2") = Q t := congrArg (field 0) same
    obtain ⟨m,τ,_,read,_,good,carried⟩ := readAtVerdict false ctx made
    have certified : Seen ex "Time" [Q (F τ "t.1")] l := by rw [carried,stamp]; exact time
    exact goodBeforeReveal ctx read good leak (Std.lt_trans earlier (timeBeforeRead ctx read certified))
  · obtain rfl := List.mem_singleton.mp b
    obtain ⟨m,τ,_,blamed,_⟩ := CausalPredecessor.LocalStateHistory.earlier 39 40 [] ok made (.head _) (by decide +kernel)
    have built : ((TArg 39 0).inst τ).Built deep.sig := deep.built_term (by intro h; contradiction) blamed.sorted _ (by decide +kernel)
    exact empty ⟨_,built,t,htime,c,hc,i,tick m,judged,(blamed.firingAt ok).action (act0 39) (.head _)⟩

end OCSPS
