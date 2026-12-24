import Distribution.examples.csf18_xor.CRxor.SharedResults

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.features.xor.CRxor.alive.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CRXOR.deep _root_.CRXOR.alive.deep :=
  _root_.CRXOR.alive.holds
