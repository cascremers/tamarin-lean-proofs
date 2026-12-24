import Distribution.examples.features.auto_sources.spore.SpliceAS_2.SpliceAS2ResponderAgreementProofs
import Distribution.examples.features.auto_sources.spore.SpliceAS_2.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SpliceAS_2.agreement_B` of `examples/features/auto-sources/spore/SpliceAS_2.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS_2.agreement_B.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SpliceAS_2.deep _root_.SpliceAS_2.agreement_B.deep :=
  SpliceAS_2.agreement_B.semantics_iff.2 SpliceAS_2.agreement_B_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS_2.agreement_B.holds via SpliceAS_2.agreement_B_proof
