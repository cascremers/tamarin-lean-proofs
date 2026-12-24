import Distribution.examples.features.auto_sources.spore.Nssk.NsskInitiatorAgreementProofs
import Generated.Correspondence.Distribution.examples.features.auto_sources.spore.Nssk.Theory
import TamarinDyLean.SemanticsHolds

/-- `Nssk.agreement_A` of `examples/features/auto-sources/spore/Nssk.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Nssk.agreement_A.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Nssk.deep _root_.Nssk.agreement_A.deep :=
  Nssk.agreement_A.semantics_iff.2 Nssk.agreement_A_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Nssk.agreement_A.holds via Nssk.agreement_A_proof
