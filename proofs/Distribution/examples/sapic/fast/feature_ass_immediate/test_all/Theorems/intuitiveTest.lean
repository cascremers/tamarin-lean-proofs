import Distribution.examples.sapic.fast.feature_ass_immediate.test_all.Proofs
import Distribution.examples.sapic.fast.feature_ass_immediate.test_all.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `AssImmediateTestAll.intuitiveTest` of `examples/sapic/fast/feature-ass-immediate/test-all.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_ass_immediate.test_all.intuitiveTest.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.AssImmediateTestAll.deep _root_.AssImmediateTestAll.intuitiveTest.deep :=
  AssImmediateTestAll.intuitiveTest.semantics_iff.2 AssImmediateTestAll.intuitiveTest_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_ass_immediate.test_all.intuitiveTest.holds via AssImmediateTestAll.intuitiveTest_proof
