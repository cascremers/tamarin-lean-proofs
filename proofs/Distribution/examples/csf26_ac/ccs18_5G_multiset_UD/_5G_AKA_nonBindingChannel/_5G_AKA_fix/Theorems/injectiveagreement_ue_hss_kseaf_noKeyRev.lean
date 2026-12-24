import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.ACAKAFixKseafInjProofs
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_aka_fix.injectiveagreement_ue_hss_kseaf_noKeyRev` of `examples/csf26-ac/ccs18-5G-multiset-UD/5G-AKA-nonBindingChannel/5G_AKA_fix.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.injectiveagreement_ue_hss_kseaf_noKeyRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka_fix».deep _root_.«5G_aka_fix».injectiveagreement_ue_hss_kseaf_noKeyRev.deep :=
  «5G_aka_fix».injectiveagreement_ue_hss_kseaf_noKeyRev.semantics_iff.2 «5G_aka_fix».injectiveagreement_ue_hss_kseaf_noKeyRev_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.injectiveagreement_ue_hss_kseaf_noKeyRev.holds via «5G_aka_fix».injectiveagreement_ue_hss_kseaf_noKeyRev_proof
