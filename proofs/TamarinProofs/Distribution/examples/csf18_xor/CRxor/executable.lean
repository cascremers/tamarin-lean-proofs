import TamarinSemanticsHolds.TamarinReplay.examples.csf18_xor.CRxor.executable

theorem TamarinProofs.Distribution.examples.csf18_xor.CRxor.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CRXOR.deep _root_.CRXOR.executable.deep :=
  _root_.CRXOR.executable.holds
