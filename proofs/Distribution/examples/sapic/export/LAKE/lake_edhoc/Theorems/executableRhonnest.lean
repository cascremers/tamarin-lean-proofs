import Distribution.examples.sapic.export.LAKE.lake_edhoc.Replay.executableRhonnest
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `edhoc.executableRhonnest` of `examples/sapic/export/LAKE/lake-edhoc.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.LAKE.lake_edhoc.executableRhonnest.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.edhoc.deep _root_.edhoc.executableRhonnest.deep :=
  edhoc.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.LAKE.lake_edhoc.executableRhonnest.holds via edhoc.Replay.proof
