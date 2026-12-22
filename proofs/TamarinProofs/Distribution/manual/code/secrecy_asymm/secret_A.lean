import TamarinSemanticsHolds.TamarinTests.SecrecyAsymmDyLeanProofs

theorem TamarinProofs.Distribution.manual.code.secrecy_asymm.secret_A.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.secrecy_asym_enc.deep _root_.secrecy_asym_enc.secret_A.deep :=
  _root_.secrecy_asym_enc.secret_A.holds
