import Distribution.examples.features.auto_sources.spore.CCITT_X509_1.Proofs
import Distribution.examples.features.auto_sources.spore.CCITT_X509_1.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CcittX509_1.agreement_B` of `examples/features/auto-sources/spore/CCITT_X509_1.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.CCITT_X509_1.agreement_B.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CcittX509_1.deep _root_.CcittX509_1.agreement_B.deep :=
  CcittX509_1.agreement_B.semantics_iff.2 CcittX509_1.agreement_B_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.CCITT_X509_1.agreement_B.holds via CcittX509_1.agreement_B_proof
