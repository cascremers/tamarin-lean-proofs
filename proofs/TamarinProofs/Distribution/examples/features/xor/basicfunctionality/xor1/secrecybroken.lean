import TamarinSemanticsHolds.TamarinReplay.examples.features.xor.basicfunctionality.xor1.secrecybroken

theorem TamarinProofs.Distribution.examples.features.xor.basicfunctionality.xor1.secrecybroken.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.xor1.deep _root_.xor1.secrecybroken.deep :=
  _root_.xor1.secrecybroken.fails
