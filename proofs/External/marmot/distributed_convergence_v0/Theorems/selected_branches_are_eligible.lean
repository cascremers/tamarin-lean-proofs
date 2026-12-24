import External.marmot.distributed_convergence_v0.selected_branches_are_eligible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `distributed_convergence_v0.selected_branches_are_eligible` of `corpus-large/marmot/distributed_convergence_v0.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.marmot.distributed_convergence_v0.selected_branches_are_eligible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.distributed_convergence_v0.deep _root_.distributed_convergence_v0.selected_branches_are_eligible.deep :=
  distributed_convergence_v0.selected_branches_are_eligible.proof
#semantics_holds_axioms TamarinProofs.Large.marmot.distributed_convergence_v0.selected_branches_are_eligible.holds via distributed_convergence_v0.selected_branches_are_eligible.proof
