import Distribution.examples.features.auto_sources.spore.SpliceAS_3.SpliceAS3ResponderAgreementProofs
import Generated.Correspondence.Distribution.examples.features.auto_sources.spore.SpliceAS_3.Theory
import TamarinDyLean.SemanticsHolds

/-- `SpliceAS_3.agreement_B` of `examples/features/auto-sources/spore/SpliceAS_3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS_3.agreement_B.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SpliceAS_3.deep _root_.SpliceAS_3.agreement_B.deep :=
  SpliceAS_3.agreement_B.semantics_iff.2 SpliceAS_3.agreement_B_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.SpliceAS_3.agreement_B.holds via SpliceAS_3.agreement_B_proof
