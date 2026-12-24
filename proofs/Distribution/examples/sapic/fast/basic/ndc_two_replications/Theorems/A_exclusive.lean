import Distribution.examples.sapic.fast.basic.ndc_two_replications.Proofs
import Distribution.examples.sapic.fast.basic.ndc_two_replications.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NDCTwoReplications.A_exclusive` of `examples/sapic/fast/basic/ndc-two-replications.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_two_replications.A_exclusive.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NDCTwoReplications.deep _root_.NDCTwoReplications.A_exclusive.deep :=
  NDCTwoReplications.A_exclusive.semantics_iff.2 NDCTwoReplications.A_exclusive_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_two_replications.A_exclusive.holds via NDCTwoReplications.A_exclusive_proof
