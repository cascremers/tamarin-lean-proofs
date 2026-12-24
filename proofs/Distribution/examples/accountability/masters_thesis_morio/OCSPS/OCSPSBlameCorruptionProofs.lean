import Distribution.examples.accountability.masters_thesis_morio.OCSPS.Theory
import Distribution.examples.accountability.masters_thesis_morio.OCSPS.OcspsVerdict

namespace OCSPS
open Tamarin.Semantics Accountability
set_option maxHeartbeats 15000000

theorem acc_blamed_uniq_proof : acc_blamed_uniq := by
  apply acc_blamed_uniq.semantics_iff.mp
  intro tr adm θ ht x _ t _ c _ i j events
  obtain ⟨ex,ok,rfl⟩ := adm.1
  obtain ⟨ep,found,σ,u,made,_,same⟩ := Execution.fired_of_action (T := deep) ok events.2
  change ep ∈ [(ruleAt 39,act0 39)] at found
  obtain rfl := List.mem_singleton.mp found
  have identified : Q (ident (extract (V σ "cert.2"))) = Q x := congrArg (field 0) same
  obtain ⟨time,ev⟩ := corruptOfBlame ⟨ok,adm,θ,ht⟩ made
  refine ⟨time,?_⟩
  change Seen ex "Corrupted" [Q x] time
  rw [← identified]
  exact ev

end OCSPS
