import Distribution.examples.features.auto_sources.spore.CCITT_X509_1.Proofs
import Distribution.examples.features.auto_sources.spore.CCITT_X509_1.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `CcittX509_1.Secrecy` of `examples/features/auto-sources/spore/CCITT_X509_1.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.CCITT_X509_1.Secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.CcittX509_1.deep _root_.CcittX509_1.Secrecy.deep :=
  CcittX509_1.Secrecy.semantics_iff.2 CcittX509_1.secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.CCITT_X509_1.Secrecy.holds via CcittX509_1.secrecy_proof
