import Distribution.examples.accountability.Shared.SharedResults.WhoDunitAccountabilitySufficientProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.accountability.masters_thesis_morio.WhoDunit.acc_blamed_suff.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WhoDunit.deep _root_.WhoDunit.acc_blamed_suff.deep :=
  _root_.WhoDunit.acc_blamed_suff.holds
