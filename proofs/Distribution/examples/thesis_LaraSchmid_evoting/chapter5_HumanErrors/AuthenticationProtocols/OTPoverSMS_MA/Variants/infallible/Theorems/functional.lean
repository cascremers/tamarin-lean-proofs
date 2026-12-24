import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.OTPoverSMS_MA.Variants.infallible.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OTPoverSMS_MA_infallible.functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/OTPoverSMS_MA+infallible.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.OTPoverSMS_MA_infallible.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTPoverSMS_MA_infallible.deep _root_.OTPoverSMS_MA_infallible.functional.deep :=
  OTPoverSMS_MA_infallible.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.OTPoverSMS_MA_infallible.functional.holds via OTPoverSMS_MA_infallible.Replay.proof
