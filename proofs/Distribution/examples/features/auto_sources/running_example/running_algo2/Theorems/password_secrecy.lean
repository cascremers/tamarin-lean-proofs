import Distribution.examples.features.auto_sources.running_example.running_algo2.Proofs
import Distribution.examples.features.auto_sources.running_example.running_algo2.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `runningAlgo2.password_secrecy` of `examples/features/auto-sources/running-example/running-algo2.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.running_example.running_algo2.password_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.runningAlgo2.deep _root_.runningAlgo2.password_secrecy.deep :=
  runningAlgo2.password_secrecy.semantics_iff.2 runningAlgo2.password_secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.running_example.running_algo2.password_secrecy.holds via runningAlgo2.password_secrecy_proof
