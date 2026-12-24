import Distribution.examples.accountability.Shared.SharedResults.WhoDunitAccountabilityUniquenessProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.accountability.masters_thesis_morio.WhoDunit.acc_blamed_uniq.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WhoDunit.deep _root_.WhoDunit.acc_blamed_uniq.deep :=
  _root_.WhoDunit.acc_blamed_uniq.holds
