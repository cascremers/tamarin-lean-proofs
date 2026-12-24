import Distribution.examples.features.private_function_symbols.test.Replay.secretF
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `privateFunctionTest.secretF` of `examples/features/private_function_symbols/test.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.private_function_symbols.test.secretF.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.privateFunctionTest.deep _root_.privateFunctionTest.secretF.deep :=
  privateFunctionTest.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.private_function_symbols.test.secretF.fails via privateFunctionTest.Replay.refutation
