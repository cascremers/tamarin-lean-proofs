import Distribution.examples.features.auto_sources.spore.Otway_Rees.OtwayReesInitiatorInjectiveProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Otway_Rees.injectiveagreement_A` of `examples/features/auto-sources/spore/Otway-Rees.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Otway_Rees.injectiveagreement_A.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Otway_Rees.deep _root_.Otway_Rees.injectiveagreement_A.deep :=
  Otway_Rees.injectiveagreement_A_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Otway_Rees.injectiveagreement_A.holds via Otway_Rees.injectiveagreement_A_proof
