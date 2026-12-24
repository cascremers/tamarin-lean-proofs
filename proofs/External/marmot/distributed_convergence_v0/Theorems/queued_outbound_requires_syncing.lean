import External.marmot.distributed_convergence_v0.queued_outbound_requires_syncing
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `distributed_convergence_v0.queued_outbound_requires_syncing` of `corpus-large/marmot/distributed_convergence_v0.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.marmot.distributed_convergence_v0.queued_outbound_requires_syncing.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.distributed_convergence_v0.deep _root_.distributed_convergence_v0.queued_outbound_requires_syncing.deep :=
  distributed_convergence_v0.queued_outbound_requires_syncing.proof
#semantics_holds_axioms TamarinProofs.Large.marmot.distributed_convergence_v0.queued_outbound_requires_syncing.holds via distributed_convergence_v0.queued_outbound_requires_syncing.proof
