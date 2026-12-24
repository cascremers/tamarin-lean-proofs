import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.Shared.SharedResults.GjmA2b2InitiatorFairnessProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_fullfairnessA.fullfairnessA.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GJMLocks.deep _root_.GJMLocks.fullfairnessA.deep :=
  _root_.GJMLocks.fullfairnessA.holds
