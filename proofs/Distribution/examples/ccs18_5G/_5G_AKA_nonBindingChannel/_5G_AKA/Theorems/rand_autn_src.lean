import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.AKASourcesProofs
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_aka.rand_autn_src` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.rand_autn_src.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka».deep _root_.«5G_aka».rand_autn_src.deep :=
  «5G_aka».rand_autn_src.semantics_iff.2 «5G_aka».rand_autn_src_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.rand_autn_src.holds via «5G_aka».rand_autn_src_proof
