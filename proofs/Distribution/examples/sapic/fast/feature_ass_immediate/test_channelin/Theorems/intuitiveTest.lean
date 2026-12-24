import Distribution.examples.sapic.fast.feature_ass_immediate.test_channelin.Proofs
import Distribution.examples.sapic.fast.feature_ass_immediate.test_channelin.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `AssImmediateChannelIn.intuitiveTest` of `examples/sapic/fast/feature-ass-immediate/test-channelin.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_ass_immediate.test_channelin.intuitiveTest.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.AssImmediateChannelIn.deep _root_.AssImmediateChannelIn.intuitiveTest.deep :=
  AssImmediateChannelIn.intuitiveTest.semantics_iff.2 AssImmediateChannelIn.intuitiveTest_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_ass_immediate.test_channelin.intuitiveTest.holds via AssImmediateChannelIn.intuitiveTest_proof
