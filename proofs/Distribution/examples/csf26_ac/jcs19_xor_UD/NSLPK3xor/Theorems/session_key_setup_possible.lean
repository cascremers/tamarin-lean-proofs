import Distribution.examples.csf26_ac.Shared.SharedResults.Csf26NSLPK3xorSessionSetupProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.NSLPK3xor.session_key_setup_possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSLPK3XOR.deep _root_.NSLPK3XOR.session_key_setup_possible.deep :=
  _root_.NSLPK3XOR.session_key_setup_possible.holds
