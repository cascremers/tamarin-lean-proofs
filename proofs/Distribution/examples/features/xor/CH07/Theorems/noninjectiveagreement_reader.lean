import Distribution.examples.csf18_xor.CH07.SharedResults

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.features.xor.CH07.noninjectiveagreement_reader.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CH07.deep _root_.CH07.noninjectiveagreement_reader.deep :=
  _root_.CH07.noninjectiveagreement_reader.holds
