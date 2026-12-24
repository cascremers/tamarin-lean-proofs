import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessA.Theory
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessA.BeyondSapicGjmTimelinessAProofs
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.GjmResponderTemplates

open DY Tamarin Tamarin.SapicR
open Tamarin.Notation

namespace GJMLocks
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

run_cmd GjmResponderTemplates.shorterProgress

run_cmd GjmResponderTemplates.delivery

/-- Each responder run either completes the direct exchange or uses the reliable channel to
obtain the trusted party's response. Its fresh session name identifies the intended recipient. -/
theorem timelinessB_proof : timelinessB := by
  intro tr reachable linear hr i a b t sid start
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint reachable
  have hl := (linear_build trace_disjoint es).1 linear
  have allRestrictions := hr
  obtain ⟨-, -, -, simulated, -, -, -, -, -, -, -, -, genuine, -⟩ := hr
  obtain ⟨p, r, σ, hs, step, rfl, hm⟩ := step_of trace_disjoint hes start
  rule_cases mem_rules step.mem at hm
  all_goals simp at hm
  all_goals obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
  · rcases honestResponderProgress hes hl genuine step with direct | ⟨_, _, request⟩
    · exact .inl (.inl direct)
    · exact deliverResolveB hes hl allRestrictions (fun h => honestSidDistinct hes step h) request
  · rcases simulatedResponderProgress hes hl simulated step with direct | ⟨_, _, request⟩
    · exact .inl (.inl direct)
    · exact (simulatedRequestImpossible hes allRestrictions request).elim

end GJMLocks
