import Distribution.examples.features.xor.Shared.SharedResults.XorLAK06StateSecrecyProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.features.xor.LAK06_state_attack_nonInjectiveAgreementReader.helpingUpdateKey.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06_state.deep _root_.LAK06_state.helpingUpdateKey.deep :=
  _root_.LAK06_state.helpingUpdateKey.holds
