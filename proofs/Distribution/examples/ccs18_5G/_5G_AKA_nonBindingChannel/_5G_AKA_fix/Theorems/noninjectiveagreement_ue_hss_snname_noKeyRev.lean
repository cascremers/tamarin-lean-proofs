import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA_fix.AKAFixLabelProofs
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA_fix.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_aka_fix.noninjectiveagreement_ue_hss_snname_noKeyRev` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA_fix.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA_fix.noninjectiveagreement_ue_hss_snname_noKeyRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka_fix».deep _root_.«5G_aka_fix».noninjectiveagreement_ue_hss_snname_noKeyRev.deep :=
  «5G_aka_fix».noninjectiveagreement_ue_hss_snname_noKeyRev.semantics_iff.2 «5G_aka_fix».noninjectiveagreement_ue_hss_snname_noKeyRev_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA_fix.noninjectiveagreement_ue_hss_snname_noKeyRev.holds via «5G_aka_fix».noninjectiveagreement_ue_hss_snname_noKeyRev_proof
