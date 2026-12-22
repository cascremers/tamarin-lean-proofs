import TamarinSemanticsHolds.TamarinReplay.examples.features.xor.CR.executable

theorem TamarinProofs.Distribution.examples.features.xor.CR.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CR.deep _root_.CR.executable.deep :=
  _root_.CR.executable.holds
