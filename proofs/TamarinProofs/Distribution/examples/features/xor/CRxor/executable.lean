import TamarinSemanticsHolds.TamarinReplay.examples.features.xor.CRxor.executable

theorem TamarinProofs.Distribution.examples.features.xor.CRxor.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CRXOR.deep _root_.CRXOR.executable.deep :=
  _root_.CRXOR.executable.holds
