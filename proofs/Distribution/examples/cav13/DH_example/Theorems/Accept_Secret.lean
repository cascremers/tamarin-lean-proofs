import Distribution.manual.code.example.SharedResults

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.cav13.DH_example.Accept_Secret.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ex1.deep _root_.ex1.Accept_Secret.deep :=
  _root_.ex1.Accept_Secret.holds
