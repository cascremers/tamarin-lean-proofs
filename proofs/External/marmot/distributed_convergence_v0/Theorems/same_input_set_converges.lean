import External.marmot.distributed_convergence_v0.same_input_set_converges
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `distributed_convergence_v0.same_input_set_converges` of `corpus-large/marmot/distributed_convergence_v0.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.marmot.distributed_convergence_v0.same_input_set_converges.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.distributed_convergence_v0.deep _root_.distributed_convergence_v0.same_input_set_converges.deep :=
  distributed_convergence_v0.same_input_set_converges.proof
#semantics_holds_axioms TamarinProofs.Large.marmot.distributed_convergence_v0.same_input_set_converges.holds via distributed_convergence_v0.same_input_set_converges.proof
