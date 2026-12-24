import Distribution.examples.thesis_benedikt.running_examples.DH_Message_Deduction.Replay.key_deducible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DH_Message_Deduction.key_deducible` of `examples/thesis-benedikt/running-examples/DH_Message_Deduction.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_benedikt.running_examples.DH_Message_Deduction.key_deducible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DH_Message_Deduction.deep _root_.DH_Message_Deduction.key_deducible.deep :=
  DH_Message_Deduction.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_benedikt.running_examples.DH_Message_Deduction.key_deducible.holds via DH_Message_Deduction.Replay.proof
