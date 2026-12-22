import TamarinSemanticsHolds.TamarinReplay.examples.features.xor.basicfunctionality.xor5.secrecybroken

theorem TamarinProofs.Distribution.examples.features.xor.basicfunctionality.xor5.secrecybroken.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.xor5.deep _root_.xor5.secrecybroken.deep :=
  _root_.xor5.secrecybroken.fails
