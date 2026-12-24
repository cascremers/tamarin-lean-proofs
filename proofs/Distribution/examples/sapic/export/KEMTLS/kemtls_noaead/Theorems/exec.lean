import Distribution.examples.sapic.export.KEMTLS.kemtls_noaead.Replay.exec
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `KEMTLS.exec` of `examples/sapic/export/KEMTLS/kemtls-noaead.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.KEMTLS.kemtls_noaead.exec.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.KEMTLS.deep _root_.KEMTLS.exec.deep :=
  KEMTLS.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.KEMTLS.kemtls_noaead.exec.holds via KEMTLS.Replay.proof
