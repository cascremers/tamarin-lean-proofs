import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.OTPoverSMS_MA.Variants.untrained.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OTPoverSMS_MA_untrained.functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/OTPoverSMS_MA+untrained.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.OTPoverSMS_MA_untrained.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTPoverSMS_MA_untrained.deep _root_.OTPoverSMS_MA_untrained.functional.deep :=
  OTPoverSMS_MA_untrained.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.OTPoverSMS_MA_untrained.functional.holds via OTPoverSMS_MA_untrained.Replay.proof
