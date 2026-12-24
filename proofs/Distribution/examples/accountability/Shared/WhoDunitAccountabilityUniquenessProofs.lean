import Distribution.examples.accountability.Shared.SapicRWhoDunit
import Distribution.examples.accountability.Shared.WhoDunitVerifiedReports

namespace WhoDunit
open Tamarin.Semantics Blame

/-- If the judge blames the sender, the trace contains its corruption event. -/
theorem acc_blamed_uniq_proof : acc_blamed_uniq := by
  apply acc_blamed_uniq.semantics_iff.1
  intro tr adm θ ht x _ sid _ t blame
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨ep,he,σ,i,f,rfl,matchEvent⟩ := Execution.fired_of_action (T := deep) valid
    (time := t) (f := ⟨"Blame",false,[Q sid,Q x]⟩) blame
  change ep ∈ [(R[58],R[58].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have eq := congrArg Tamarin.Semantics.Fact.args matchEvent
  change [Q (msg σ "sid.1"),Q (pub σ "x.1")] = [Q sid,Q x] at eq
  have who := (List.cons.inj (List.cons.inj eq).2).1
  obtain ⟨j,seen⟩ := corruptionOfBlame ⟨ex,valid,adm,θ,ht⟩ f
  change ex.trace.actionOccursAt ⟨"Corrupted",false,[Q (message (P σ "x.1"))]⟩ j at seen
  rw [messageClass,who] at seen
  exact ⟨j,seen⟩

end WhoDunit
