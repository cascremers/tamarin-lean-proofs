import Distribution.examples.csf26_ac.Shared.SharedResults.ACJouxEphkRevReplayProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.bilinear.Joux_EphkRev.Session_Key_Secrecy_PFS.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Joux_EphkRev.deep _root_.Joux_EphkRev.Session_Key_Secrecy_PFS.deep :=
  _root_.Joux_EphkRev.Session_Key_Secrecy_PFS.fails
