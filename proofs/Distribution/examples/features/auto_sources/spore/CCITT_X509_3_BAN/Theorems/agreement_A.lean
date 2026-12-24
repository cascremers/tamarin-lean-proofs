import Distribution.examples.features.auto_sources.spore.CCITT_X509_3_BAN.Proofs
import Distribution.examples.features.auto_sources.spore.CCITT_X509_3_BAN.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CcittX509_3_BAN.agreement_A` of `examples/features/auto-sources/spore/CCITT_X509_3_BAN.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.CCITT_X509_3_BAN.agreement_A.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CcittX509_3_BAN.deep _root_.CcittX509_3_BAN.agreement_A.deep :=
  CcittX509_3_BAN.agreement_A.semantics_iff.2 CcittX509_3_BAN.agreement_A_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.CCITT_X509_3_BAN.agreement_A.holds via CcittX509_3_BAN.agreement_A_proof
