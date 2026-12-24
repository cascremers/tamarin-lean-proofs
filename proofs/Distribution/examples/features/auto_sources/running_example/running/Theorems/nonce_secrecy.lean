import Distribution.examples.features.auto_sources.running_example.running.Proofs
import Distribution.examples.features.auto_sources.running_example.running.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `runningV2.nonce_secrecy` of `examples/features/auto-sources/running-example/running.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.running_example.running.nonce_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.runningV2.deep _root_.runningV2.nonce_secrecy.deep :=
  runningV2.nonce_secrecy.semantics_iff.2 runningV2.nonce_secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.running_example.running.nonce_secrecy.holds via runningV2.nonce_secrecy_proof
