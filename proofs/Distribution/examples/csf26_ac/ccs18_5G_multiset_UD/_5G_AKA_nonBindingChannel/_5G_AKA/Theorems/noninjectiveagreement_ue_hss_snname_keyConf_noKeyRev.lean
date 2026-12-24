import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKANonInjUeHssConfSnnameProofs
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_aka.noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev` of `examples/csf26-ac/ccs18-5G-multiset-UD/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka».deep _root_.«5G_aka».noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev.deep :=
  «5G_aka».noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev.semantics_iff.2 «5G_aka».noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev.holds via «5G_aka».noninjectiveagreement_ue_hss_snname_keyConf_noKeyRev_proof
