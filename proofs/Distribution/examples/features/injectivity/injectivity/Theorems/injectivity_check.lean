import Distribution.examples.features.injectivity.injectivity.Proofs
import Distribution.examples.features.injectivity.injectivity.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `injectivity.injectivity_check` of `examples/features/injectivity/injectivity.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.injectivity.injectivity.injectivity_check.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.injectivity.deep _root_.injectivity.injectivity_check.deep :=
  injectivity.injectivity_check.semantics_iff.2 injectivity.injectivity_check_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.injectivity.injectivity.injectivity_check.holds via injectivity.injectivity_check_proof
