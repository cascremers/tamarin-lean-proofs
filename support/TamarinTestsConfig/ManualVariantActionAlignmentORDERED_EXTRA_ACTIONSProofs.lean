import TamarinTestsConfig.ManualVariantActionAlignmentORDERED_EXTRA_ACTIONS
import TamarinTestsConfig.ManualVariantActionAlignmentProofsShared

namespace ManualVariantActionAlignment_ORDERED_EXTRA_ACTIONS
open scoped AlignmentWitness

theorem ac_choice_proof : ac_choice := by
  alignment_choice deep
#tamarin_check_axioms ac_choice_proof

theorem backtrack_proof : backtrack := by
  alignment_backtrack deep
#tamarin_check_axioms backtrack_proof

theorem late_proof : late := by
  alignment_late deep
#tamarin_check_axioms late_proof

theorem false_safety_refutation : ¬ false_safety := by
  alignment_counterexample deep late_proof
#tamarin_check_axioms false_safety_refutation

end ManualVariantActionAlignment_ORDERED_EXTRA_ACTIONS
