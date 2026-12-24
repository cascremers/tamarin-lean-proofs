import Distribution.examples.features.auto_sources.spore.Otway_Rees.OtwayReesServerAgreementProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Otway_Rees.agreement_S` of `examples/features/auto-sources/spore/Otway-Rees.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Otway_Rees.agreement_S.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Otway_Rees.deep _root_.Otway_Rees.agreement_S.deep :=
  Otway_Rees.agreement_S_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Otway_Rees.agreement_S.holds via Otway_Rees.agreement_S_proof
