import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_EA.Variants.untrained.Replay.functional_withAgreement
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MPAuth_EA_untrained.functional_withAgreement` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/MPAuth_EA+untrained.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_EA_untrained.functional_withAgreement.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MPAuth_EA_untrained.deep _root_.MPAuth_EA_untrained.functional_withAgreement.deep :=
  MPAuth_EA_untrained.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_EA_untrained.functional_withAgreement.holds via MPAuth_EA_untrained.Replay.proof
