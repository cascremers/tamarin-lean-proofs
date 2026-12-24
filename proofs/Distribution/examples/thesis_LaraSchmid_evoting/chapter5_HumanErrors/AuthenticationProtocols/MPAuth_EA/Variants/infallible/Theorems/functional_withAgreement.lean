import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_EA.Variants.infallible.Replay.functional_withAgreement
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MPAuth_EA_infallible.functional_withAgreement` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/MPAuth_EA+infallible.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_EA_infallible.functional_withAgreement.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MPAuth_EA_infallible.deep _root_.MPAuth_EA_infallible.functional_withAgreement.deep :=
  MPAuth_EA_infallible.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_EA_infallible.functional_withAgreement.holds via MPAuth_EA_infallible.Replay.proof
