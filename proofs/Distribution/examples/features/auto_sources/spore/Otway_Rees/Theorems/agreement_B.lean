import Distribution.examples.features.auto_sources.spore.Otway_Rees.OtwayReesResponderAgreementProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Otway_Rees.agreement_B` of `examples/features/auto-sources/spore/Otway-Rees.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Otway_Rees.agreement_B.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Otway_Rees.deep _root_.Otway_Rees.agreement_B.deep :=
  Otway_Rees.agreement_B_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Otway_Rees.agreement_B.holds via Otway_Rees.agreement_B_proof
