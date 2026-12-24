import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel._5G_AKA_fix.BC_5G_AKA_fix_HonestProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `5G_aka_fix.executability_honest` of `examples/ccs18-5G/5G-AKA-bindingChannel/5G_AKA_fix.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_bindingChannel._5G_AKA_fix.executability_honest.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.«5G_aka_fix».deep _root_.«5G_aka_fix».executability_honest.deep :=
  «5G_aka_fix».Replay.prove_executability_honest
#semantics_holds_axioms TamarinProofs.Distribution.examples.ccs18_5G._5G_AKA_bindingChannel._5G_AKA_fix.executability_honest.holds via «5G_aka_fix».Replay.prove_executability_honest
