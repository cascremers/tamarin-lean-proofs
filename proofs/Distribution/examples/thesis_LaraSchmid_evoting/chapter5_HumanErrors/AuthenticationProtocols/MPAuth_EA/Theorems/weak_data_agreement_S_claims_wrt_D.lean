import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_EA.Replay.weak_data_agreement_S_claims_wrt_D
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `MPAuth_EA.weak_data_agreement_S_claims_wrt_D` of `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/AuthenticationProtocols/MPAuth_EA.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_EA.weak_data_agreement_S_claims_wrt_D.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.MPAuth_EA.deep _root_.MPAuth_EA.weak_data_agreement_S_claims_wrt_D.deep :=
  MPAuth_EA.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.AuthenticationProtocols.MPAuth_EA.weak_data_agreement_S_claims_wrt_D.fails via MPAuth_EA.Replay.refutation
