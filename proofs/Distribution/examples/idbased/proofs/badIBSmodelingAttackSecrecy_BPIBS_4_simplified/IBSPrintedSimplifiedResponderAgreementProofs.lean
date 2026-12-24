import Distribution.examples.idbased.proofs.badIBSmodelingAttackSecrecy_BPIBS_4_simplified.Theory
import Distribution.examples.idbased.Shared.IdBasedSimplifiedResponder

namespace BP_IBS_BPIBS_4_simplified__BPIBS_v15_simplified_4002
open Tamarin.Semantics

theorem noninjectiveagreemenResponderNoSignReveal_proof : noninjectiveagreemenResponderNoSignReveal := by
  intro tr adm _ _ a _ b _ k _ i commit
  exact (IdBasedSimplifiedResponder.absent deep (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) adm.1 commit).elim

end BP_IBS_BPIBS_4_simplified__BPIBS_v15_simplified_4002
