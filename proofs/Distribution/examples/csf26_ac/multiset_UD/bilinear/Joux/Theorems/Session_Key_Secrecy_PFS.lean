import Distribution.examples.csf26_ac.Shared.SharedResults.ACJouxProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.bilinear.Joux.Session_Key_Secrecy_PFS.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Joux.deep _root_.Joux.Session_Key_Secrecy_PFS.deep :=
  _root_.Joux.Session_Key_Secrecy_PFS.holds
