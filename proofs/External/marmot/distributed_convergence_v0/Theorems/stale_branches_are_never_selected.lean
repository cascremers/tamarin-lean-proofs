import External.marmot.distributed_convergence_v0.stale_branches_are_never_selected
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `distributed_convergence_v0.stale_branches_are_never_selected` of `corpus-large/marmot/distributed_convergence_v0.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.marmot.distributed_convergence_v0.stale_branches_are_never_selected.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.distributed_convergence_v0.deep _root_.distributed_convergence_v0.stale_branches_are_never_selected.deep :=
  distributed_convergence_v0.stale_branches_are_never_selected.proof
#semantics_holds_axioms TamarinProofs.Large.marmot.distributed_convergence_v0.stale_branches_are_never_selected.holds via distributed_convergence_v0.stale_branches_are_never_selected.proof
