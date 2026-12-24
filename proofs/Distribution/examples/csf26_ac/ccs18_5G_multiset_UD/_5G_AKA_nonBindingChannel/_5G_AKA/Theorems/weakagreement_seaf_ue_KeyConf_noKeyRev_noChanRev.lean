import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKAWeakSeafUeConfProofs
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_aka.weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev` of `examples/csf26-ac/ccs18-5G-multiset-UD/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka».deep _root_.«5G_aka».weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev.deep :=
  «5G_aka».weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev.semantics_iff.2 «5G_aka».weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev.holds via «5G_aka».weakagreement_seaf_ue_KeyConf_noKeyRev_noChanRev_proof
