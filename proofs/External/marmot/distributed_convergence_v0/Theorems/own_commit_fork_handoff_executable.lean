import External.marmot.distributed_convergence_v0.Replay.own_commit_fork_handoff_executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `distributed_convergence_v0.own_commit_fork_handoff_executable` of `corpus-large/marmot/distributed_convergence_v0.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.marmot.distributed_convergence_v0.own_commit_fork_handoff_executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.distributed_convergence_v0.deep _root_.distributed_convergence_v0.own_commit_fork_handoff_executable.deep :=
  distributed_convergence_v0.Replay.proof
#semantics_holds_axioms TamarinProofs.Large.marmot.distributed_convergence_v0.own_commit_fork_handoff_executable.holds via distributed_convergence_v0.Replay.proof
