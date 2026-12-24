import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA_fix.AKAFixSourcesProofs
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA_fix.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_aka_fix.sqn_hss_invariance` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA_fix.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA_fix.sqn_hss_invariance.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka_fix».deep _root_.«5G_aka_fix».sqn_hss_invariance.deep :=
  «5G_aka_fix».sqn_hss_invariance.semantics_iff.2 «5G_aka_fix».sqn_hss_invariance_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA_fix.sqn_hss_invariance.holds via «5G_aka_fix».sqn_hss_invariance_proof
