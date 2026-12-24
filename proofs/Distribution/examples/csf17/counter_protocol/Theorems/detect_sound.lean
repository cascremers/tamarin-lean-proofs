import Distribution.examples.csf17.counter_protocol.CounterProtocolDetectProofs
import Distribution.examples.csf17.counter_protocol.Correspondence.LaterMisuseTheory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `counter_example.detect_sound` of `examples/csf17/counter-protocol.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.counter_protocol.detect_sound.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.counter_example.deep _root_.counter_example.detect_sound.deep :=
  counter_example.detect_sound.semantics_iff.2 counter_example.detect_sound_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.counter_protocol.detect_sound.holds via counter_example.detect_sound_proof
