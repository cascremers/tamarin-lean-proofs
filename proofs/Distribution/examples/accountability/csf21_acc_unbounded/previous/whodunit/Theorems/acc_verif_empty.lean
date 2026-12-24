import Distribution.examples.accountability.Shared.SharedResults.SapicRWhoDunitProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.accountability.csf21_acc_unbounded.previous.whodunit.acc_verif_empty.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WhoDunit.deep _root_.WhoDunit.acc_verif_empty.deep :=
  _root_.WhoDunit.acc_verif_empty.holds
