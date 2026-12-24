import Distribution.examples.csf26_ac.Shared.SharedResults.Csf26NSLPK3xorAttackProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.NSLPK3xor.injective_agree.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSLPK3XOR.deep _root_.NSLPK3XOR.injective_agree.deep :=
  _root_.NSLPK3XOR.injective_agree.fails
