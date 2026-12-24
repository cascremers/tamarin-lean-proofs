import Distribution.examples.csf26_ac.Shared.SharedResults.Csf26ChaumOfflineAnonymityExecutableProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.csf26_ac.fast.chaum_offline_anonymity.exec.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Chaum_Offline_Anonymity.deep _root_.Chaum_Offline_Anonymity.exec.deep :=
  _root_.Chaum_Offline_Anonymity.exec.holds
