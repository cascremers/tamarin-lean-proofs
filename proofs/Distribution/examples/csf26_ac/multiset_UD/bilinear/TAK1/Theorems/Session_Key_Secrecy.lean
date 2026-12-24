import Distribution.examples.csf26_ac.Shared.SharedResults.BpBaseACTAK1Proofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.csf26_ac.multiset_UD.bilinear.TAK1.Session_Key_Secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TAK1.deep _root_.TAK1.Session_Key_Secrecy.deep :=
  _root_.TAK1.Session_Key_Secrecy.holds
