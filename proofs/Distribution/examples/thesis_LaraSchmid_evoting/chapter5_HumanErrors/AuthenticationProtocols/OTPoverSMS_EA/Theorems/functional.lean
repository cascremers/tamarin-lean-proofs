import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.OTPoverSMS_EA.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OTPoverSMS_EA.functional` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/OTPoverSMS_EA.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.OTPoverSMS_EA.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTPoverSMS_EA.deep _root_.OTPoverSMS_EA.functional.deep :=
  OTPoverSMS_EA.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.OTPoverSMS_EA.functional.holds via OTPoverSMS_EA.Replay.proof
