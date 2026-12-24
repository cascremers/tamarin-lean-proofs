import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.NC_5G_AKA_HonestProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_aka.executability_honest` of `examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.executability_honest.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka».deep _root_.«5G_aka».executability_honest.deep :=
  «5G_aka».Replay.prove_executability_honest
#semantics_holds_axioms TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.executability_honest.holds via «5G_aka».Replay.prove_executability_honest
