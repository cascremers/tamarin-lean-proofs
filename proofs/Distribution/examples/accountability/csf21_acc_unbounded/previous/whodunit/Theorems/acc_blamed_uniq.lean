import Distribution.examples.accountability.Shared.SharedResults.WhoDunitAccountabilityUniquenessProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.accountability.csf21_acc_unbounded.previous.whodunit.acc_blamed_uniq.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WhoDunit.deep _root_.WhoDunit.acc_blamed_uniq.deep :=
  _root_.WhoDunit.acc_blamed_uniq.holds
