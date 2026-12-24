import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.ACAKAFixHonestKeyConfProofs
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_aka_fix.executability_keyConf_honest` of `examples/csf26-ac/ccs18-5G-multiset-UD/5G-AKA-nonBindingChannel/5G_AKA_fix.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.executability_keyConf_honest.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka_fix».deep _root_.«5G_aka_fix».executability_keyConf_honest.deep :=
  «5G_aka_fix».executability_keyConf_honest.semantics_iff.2 «5G_aka_fix».Replay.executability_keyConf_honest_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA_fix.executability_keyConf_honest.holds via «5G_aka_fix».Replay.executability_keyConf_honest_proof
