import Distribution.examples.features.auto_sources.spore.Nssk.NsskResponderAgreementProofs
import Distribution.examples.features.auto_sources.spore.Nssk.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Nssk.agreement_B` of `examples/features/auto-sources/spore/Nssk.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Nssk.agreement_B.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Nssk.deep _root_.Nssk.agreement_B.deep :=
  Nssk.agreement_B.semantics_iff.2 Nssk.agreement_B_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Nssk.agreement_B.holds via Nssk.agreement_B_proof
