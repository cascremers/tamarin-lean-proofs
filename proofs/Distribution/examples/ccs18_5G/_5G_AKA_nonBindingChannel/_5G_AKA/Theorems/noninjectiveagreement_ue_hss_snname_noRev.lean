import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.NC_5G_AKA_AltNameProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_aka.noninjectiveagreement_ue_hss_snname_noRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.noninjectiveagreement_ue_hss_snname_noRev.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka».deep _root_.«5G_aka».noninjectiveagreement_ue_hss_snname_noRev.deep :=
  «5G_aka».Replay.refute_noninjectiveagreement_ue_hss_snname_noRev
#semantics_holds_axioms TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.noninjectiveagreement_ue_hss_snname_noRev.fails via «5G_aka».Replay.refute_noninjectiveagreement_ue_hss_snname_noRev
