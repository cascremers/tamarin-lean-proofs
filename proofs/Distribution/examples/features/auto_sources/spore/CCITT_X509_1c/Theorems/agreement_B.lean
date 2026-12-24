import Distribution.examples.features.auto_sources.spore.CCITT_X509_1c.Proofs
import Distribution.examples.features.auto_sources.spore.CCITT_X509_1c.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CcittX509_1c.agreement_B` of `examples/features/auto-sources/spore/CCITT_X509_1c.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.CCITT_X509_1c.agreement_B.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CcittX509_1c.deep _root_.CcittX509_1c.agreement_B.deep :=
  CcittX509_1c.agreement_B.semantics_iff.2 CcittX509_1c.agreement_B_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.CCITT_X509_1c.agreement_B.holds via CcittX509_1c.agreement_B_proof
