import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_fairnessB.SharedResults.SapicGjmFairnessBProofs

set_option autoImplicit false

theorem TamarinProofs.Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_fairnessB.timelinessA.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GJMLocks.deep _root_.GJMLocks.timelinessA.deep :=
  _root_.GJMLocks.timelinessA.holds
