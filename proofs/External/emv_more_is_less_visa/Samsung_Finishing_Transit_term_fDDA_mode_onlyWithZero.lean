import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.Correctness_Samsung_NoAuthAiP_Transit_Zero_NoAuth

namespace Visa_PinPlasticAppleSamsung.Samsung_Finishing_Transit_term_fDDA_mode_onlyWithZero
open Tamarin.Semantics GroundExecution Correctness_Samsung_NoAuthAiP_Transit_Zero_NoAuth

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

private abbrev T := Visa_PinPlasticAppleSamsung.deep

/-- The same transit reader starts another poll after the completed transaction. -/
private def poll : List (Application T) :=
  [GroundBindings.protocolStep T 9 (by decide) {publicNames := [("Term", "$Term")]}]

private abbrev run := witness ++ poll

private theorem valid : T.IsAdmissibleTrace (actionsTrace run) := by
  refine ⟨scenarioTraceWith rep run (by decide +kernel) (by decide +kernel), ?_⟩
  intro r hr
  change r ∈ [once.deep,not_equal.deep,equal.deep] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  · intro θ hθ a ha u v ⟨hu,hv⟩
    exact admissible.2 once.deep (.head _) θ hθ a ha u v
      ⟨occurs_in_prefix witness poll (by change (positions run "Once").all (· < witness.length) = true; decide +kernel) hu, occurs_in_prefix witness poll (by change (positions run "Once").all (· < witness.length) = true; decide +kernel) hv⟩
  · intro θ hθ a ha u seen
    exact admissible.2 not_equal.deep (.tail _ (.head _)) θ hθ a ha u (occurs_in_prefix witness poll (by change (positions run "Neq").all (· < witness.length) = true; decide +kernel) seen)
  · intro θ hθ a ha b hb u seen
    exact admissible.2 equal.deep (.tail _ (.tail _ (.head _))) θ hθ a ha b hb u (occurs_in_prefix witness poll (by change (positions run "Eq").all (· < witness.length) = true; decide +kernel) seen)

theorem refutation : ¬ Visa_PinPlasticAppleSamsung.Samsung_Finishing_Transit_term_fDDA_mode_onlyWithZero := by
  intro claim
  let b : GroundBindings T.sig := {}
  let θ : Valuation FV PV := ⟨b.subst,fun _ => 0⟩
  have required := claim (actionsTrace run) valid θ b.sorted
    m85.term m85.built m40.term m40.built m55.term m55.built m30.term m30.built 54 32 53
    ⟨⟨54,rfl,⟨by decide,by decide⟩,.head _⟩,⟨32,rfl,⟨by decide,by decide⟩,.head _⟩,
      ⟨53,rfl,⟨by decide,by decide⟩,.tail _ (.tail _ (.head _))⟩⟩
  rcases required with ordered | ⟨_,bad⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,impossible,_⟩ := ordered
    exact (by decide : ¬ (54 : Rat) < 32) impossible
  · exact absent (steps := run) (by rfl) bad

#tamarin_check_axioms refutation
end Visa_PinPlasticAppleSamsung.Samsung_Finishing_Transit_term_fDDA_mode_onlyWithZero

