import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.OTPoverSMS_EA.Variants.untrained.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OTPoverSMS_EA_untrained.functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/OTPoverSMS_EA+untrained.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.OTPoverSMS_EA_untrained.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTPoverSMS_EA_untrained.deep _root_.OTPoverSMS_EA_untrained.functional.deep :=
  OTPoverSMS_EA_untrained.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.OTPoverSMS_EA_untrained.functional.holds via OTPoverSMS_EA_untrained.Replay.proof
