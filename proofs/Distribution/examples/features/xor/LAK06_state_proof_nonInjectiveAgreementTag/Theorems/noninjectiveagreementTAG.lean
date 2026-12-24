import Distribution.examples.features.xor.Shared.SharedResults.PrintedFeatureStateLAK06TagAgreementProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.features.xor.LAK06_state_proof_nonInjectiveAgreementTag.noninjectiveagreementTAG.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06_state.deep _root_.LAK06_state.noninjectiveagreementTAG.deep :=
  _root_.LAK06_state.noninjectiveagreementTAG.holds
