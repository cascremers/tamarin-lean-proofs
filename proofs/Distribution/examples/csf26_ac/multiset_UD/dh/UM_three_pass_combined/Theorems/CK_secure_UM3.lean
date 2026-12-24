import Distribution.examples.csf26_ac.Shared.SharedResults.ACUmThreePassCombinedProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.dh.UM_three_pass_combined.CK_secure_UM3.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.UM_three_pass_combined.deep _root_.UM_three_pass_combined.CK_secure_UM3.deep :=
  _root_.UM_three_pass_combined.CK_secure_UM3.fails
