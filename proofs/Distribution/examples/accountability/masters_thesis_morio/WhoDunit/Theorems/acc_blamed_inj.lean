import Distribution.examples.accountability.Shared.SharedResults.SapicRWhoDunitProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.accountability.masters_thesis_morio.WhoDunit.acc_blamed_inj.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WhoDunit.deep _root_.WhoDunit.acc_blamed_inj.deep :=
  _root_.WhoDunit.acc_blamed_inj.holds
