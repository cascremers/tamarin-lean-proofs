import Distribution.examples.features.auto_sources.spore.Otway_Rees.OtwayReesResponderInjectiveProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Otway_Rees.injectiveagreement_B` of `examples/features/auto-sources/spore/Otway-Rees.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Otway_Rees.injectiveagreement_B.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Otway_Rees.deep _root_.Otway_Rees.injectiveagreement_B.deep :=
  Otway_Rees.injectiveagreement_B_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Otway_Rees.injectiveagreement_B.holds via Otway_Rees.injectiveagreement_B_proof
