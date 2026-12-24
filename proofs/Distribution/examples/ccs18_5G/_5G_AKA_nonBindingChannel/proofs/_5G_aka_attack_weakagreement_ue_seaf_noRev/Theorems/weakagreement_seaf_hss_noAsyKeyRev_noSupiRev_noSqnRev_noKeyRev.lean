import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_weakagreement_ue_seaf_noRev.Replay.weakagreement_seaf_hss_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_aka.weakagreement_seaf_hss_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/proofs/5G_aka_attack_weakagreement_ue_seaf_noRev.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_weakagreement_ue_seaf_noRev.weakagreement_seaf_hss_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka».deep _root_.«5G_aka».weakagreement_seaf_hss_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev.deep :=
  «5G_aka».Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel.proofs._5G_aka_attack_weakagreement_ue_seaf_noRev.weakagreement_seaf_hss_noAsyKeyRev_noSupiRev_noSqnRev_noKeyRev.fails via «5G_aka».Replay.refutation
