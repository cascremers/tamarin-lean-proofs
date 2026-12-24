import Distribution.examples.sapic.export.KEMTLS.kemtls_noaead.Proofs
import Distribution.examples.sapic.export.KEMTLS.kemtls_noaead.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `KEMTLS.auth` of `examples/sapic/export/KEMTLS/kemtls-noaead.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.KEMTLS.kemtls_noaead.auth.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.KEMTLS.deep _root_.KEMTLS.auth.deep :=
  KEMTLS.auth.semantics_iff.2 KEMTLS.auth_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.KEMTLS.kemtls_noaead.auth.holds via KEMTLS.auth_proof
