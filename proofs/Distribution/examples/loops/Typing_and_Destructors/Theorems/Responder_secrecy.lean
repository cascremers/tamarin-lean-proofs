import Distribution.examples.loops.Typing_and_Destructors.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Typing_and_Destructors.Responder_secrecy` of `examples/loops/Typing_and_Destructors.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.loops.Typing_and_Destructors.Responder_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Typing_and_Destructors.deep _root_.Typing_and_Destructors.Responder_secrecy.deep :=
  Typing_and_Destructors.Responder_secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.loops.Typing_and_Destructors.Responder_secrecy.holds via Typing_and_Destructors.Responder_secrecy_proof
