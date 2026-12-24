import Distribution.examples.jcs19_xor.LAK06_state.SharedResults.XorLAK06StateProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.features.xor.LAK06_state.helpingUpdateKey.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06_state.deep _root_.LAK06_state.helpingUpdateKey.deep :=
  _root_.LAK06_state.helpingUpdateKey.holds
