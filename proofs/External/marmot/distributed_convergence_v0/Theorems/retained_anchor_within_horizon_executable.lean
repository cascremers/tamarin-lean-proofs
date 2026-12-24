import External.marmot.distributed_convergence_v0.Replay.retained_anchor_within_horizon_executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `distributed_convergence_v0.retained_anchor_within_horizon_executable` of `corpus-large/marmot/distributed_convergence_v0.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.marmot.distributed_convergence_v0.retained_anchor_within_horizon_executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.distributed_convergence_v0.deep _root_.distributed_convergence_v0.retained_anchor_within_horizon_executable.deep :=
  distributed_convergence_v0.Replay.proof
#semantics_holds_axioms TamarinProofs.Large.marmot.distributed_convergence_v0.retained_anchor_within_horizon_executable.holds via distributed_convergence_v0.Replay.proof
