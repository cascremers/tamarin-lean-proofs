import Distribution.examples.features.xor.basicfunctionality.testConstructor.Replay.secret2
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `testConstructor.secret2` of `examples/features/xor/basicfunctionality/testConstructor.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.basicfunctionality.testConstructor.secret2.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.testConstructor.deep _root_.testConstructor.secret2.deep :=
  testConstructor.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.basicfunctionality.testConstructor.secret2.fails via testConstructor.Replay.refutation
