import External.marmot.distributed_convergence_v0.FixtureInvariant
import TamarinDyLean.ProtocolProofs.PrefixBudget

namespace distributed_convergence_v0.app_invalidation_disposition_once_per_app
open Tamarin.Semantics PrefixBudget Fixtures

private def flow : Flow :=
  ⟨["AppInvalidationCandidate", "AppInvalidationDispositionReady"], "AppInvalidationDisposition", 2, ⟨"run",.fresh⟩⟩

theorem proof : distributed_convergence_v0.app_invalidation_disposition_once_per_app := by
  intro tr adm θ _ run _ app _ branchA _ reasonA _ branchB _ reasonB _ i j observed
  exact flow.uniqueTime (T := distributed_convergence_v0.deep) (by decide +kernel) (by decide +kernel) lit_inj
    adm.1 (cls run) [cls app]
    (f := ⟨"AppInvalidationDisposition", false, [cls run, cls app, cls branchA, cls reasonA]⟩)
    (h := ⟨"AppInvalidationDisposition", false, [cls run, cls app, cls branchB, cls reasonB]⟩)
    rfl rfl rfl rfl observed.1 observed.2

#tamarin_check_axioms proof
end distributed_convergence_v0.app_invalidation_disposition_once_per_app
