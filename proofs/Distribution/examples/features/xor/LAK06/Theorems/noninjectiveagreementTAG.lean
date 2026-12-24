import Distribution.examples.csf18_xor.LAK06.SharedResults.FeatureLAK06TagAgreementProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.features.xor.LAK06.noninjectiveagreementTAG.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06.deep _root_.LAK06.noninjectiveagreementTAG.deep :=
  _root_.LAK06.noninjectiveagreementTAG.holds
