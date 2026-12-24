import Distribution.examples.regression.trace.partial_evaluation_export.ReplayModel
import TamarinDyLean.Cert.ActionOrigin
import TamarinDyLean.Replay.Kernel

namespace PartialEvaluationExport.Replay
open DY Tamarin Tamarin.Semantics TamarinDyLean

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
#tamarin_model_correspondence

/- The NaturalUse guard rules out two below itself. -/
theorem embedded_restriction_second_refutation : ¬ embedded_restriction_second := by
  certify_origin_no_trace PartialEvaluationExport.deep embedded_restriction_second.deep

/- Only the two seeded values can reach the state premise of Unreachable. -/
theorem pruned_family_unreachable_refutation : ¬ pruned_family_unreachable := by
  certify_origin_no_trace PartialEvaluationExport.deep pruned_family_unreachable.deep

/- The cancellation guard on the generic Dec variant excludes the only
way a decryption could be equal to the fresh name logged by Secret. -/
theorem unreduced_secret_refutation : ¬ unreduced_secret := by
  certify_origin_no_trace PartialEvaluationExport.deep unreduced_secret.deep

#tamarin_check_axioms embedded_restriction_second_refutation
#tamarin_check_axioms pruned_family_unreachable_refutation
#tamarin_check_axioms unreduced_secret_refutation
end PartialEvaluationExport.Replay
