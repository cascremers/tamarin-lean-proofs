import External.marmot.distributed_convergence_v0.no_conflicting_better_for_same_run
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `distributed_convergence_v0.no_conflicting_better_for_same_run` of `corpus-large/marmot/distributed_convergence_v0.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.marmot.distributed_convergence_v0.no_conflicting_better_for_same_run.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.distributed_convergence_v0.deep _root_.distributed_convergence_v0.no_conflicting_better_for_same_run.deep :=
  distributed_convergence_v0.no_conflicting_better_for_same_run.proof
#semantics_holds_axioms TamarinProofs.Large.marmot.distributed_convergence_v0.no_conflicting_better_for_same_run.holds via distributed_convergence_v0.no_conflicting_better_for_same_run.proof
