import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.NC_5G_AKA_HssOnlyHssProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_aka.weakagreement_hss_seaf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.weakagreement_hss_seaf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka».deep _root_.«5G_aka».weakagreement_hss_seaf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev.deep :=
  «5G_aka».Replay.refute_weakagreement_hss_seaf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev
#semantics_holds_axioms TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.weakagreement_hss_seaf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev.fails via «5G_aka».Replay.refute_weakagreement_hss_seaf_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev
