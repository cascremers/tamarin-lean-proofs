import External.marmot.distributed_convergence_v0.FixtureInvariant
import TamarinDyLean.ProtocolProofs.PrefixBudget

namespace distributed_convergence_v0.accepted_app_output_once_per_client_app
open Tamarin.Semantics PrefixBudget Fixtures

private def flow : Flow :=
  ⟨["AppOutputCandidate"], "AcceptedAppOutput", 3, ⟨"run",.fresh⟩⟩

theorem proof : distributed_convergence_v0.accepted_app_output_once_per_client_app := by
  intro tr adm θ _ run _ client _ app _ branchA _ branchB _ i j observed
  exact flow.uniqueTime (T := distributed_convergence_v0.deep) (by decide +kernel) (by decide +kernel) lit_inj
    adm.1 (cls run) [cls client, cls app]
    (f := ⟨"AcceptedAppOutput", false, [cls run, cls client, cls app, cls branchA]⟩)
    (h := ⟨"AcceptedAppOutput", false, [cls run, cls client, cls app, cls branchB]⟩)
    rfl rfl rfl rfl observed.1 observed.2

#tamarin_check_axioms proof
end distributed_convergence_v0.accepted_app_output_once_per_client_app
