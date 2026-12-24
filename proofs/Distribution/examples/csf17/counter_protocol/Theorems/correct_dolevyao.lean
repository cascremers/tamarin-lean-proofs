import Distribution.examples.csf17.counter_protocol.CounterProtocolDYProofs
import Distribution.examples.csf17.counter_protocol.Correspondence.DyLeanTheory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `counter_example.correct_dolevyao` of `examples/csf17/counter-protocol.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.counter_protocol.correct_dolevyao.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.counter_example.deep _root_.counter_example.correct_dolevyao.deep :=
  counter_example.correct_dolevyao.semantics_iff.2 counter_example.correct_dolevyao_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.counter_protocol.correct_dolevyao.holds via counter_example.correct_dolevyao_proof
