import TamarinSemanticsHolds.TamarinTests.XorCRxorProofs

theorem TamarinProofs.Distribution.examples.features.xor.CRxor.alive.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CRXOR.deep _root_.CRXOR.alive.deep :=
  _root_.CRXOR.alive.holds
