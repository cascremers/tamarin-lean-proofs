import Distribution.examples.features.auto_sources.spore.Nssk_amended.NsskAmendedInitiatorAgreementProofs
import Generated.Correspondence.Distribution.examples.features.auto_sources.spore.Nssk_amended.Theory
import TamarinDyLean.SemanticsHolds

/-- `Nssk_amended.agreement_A` of `examples/features/auto-sources/spore/Nssk_amended.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Nssk_amended.agreement_A.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Nssk_amended.deep _root_.Nssk_amended.agreement_A.deep :=
  Nssk_amended.agreement_A.semantics_iff.2 Nssk_amended.agreement_A_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Nssk_amended.agreement_A.holds via Nssk_amended.agreement_A_proof
