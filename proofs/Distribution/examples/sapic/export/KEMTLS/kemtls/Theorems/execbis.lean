import Distribution.examples.sapic.export.KEMTLS.kemtls.Replay.execbis
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `KEMTLS.execbis` of `examples/sapic/export/KEMTLS/kemtls.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.KEMTLS.kemtls.execbis.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.KEMTLS.deep _root_.KEMTLS.execbis.deep :=
  KEMTLS.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.KEMTLS.kemtls.execbis.holds via KEMTLS.Replay.proof
