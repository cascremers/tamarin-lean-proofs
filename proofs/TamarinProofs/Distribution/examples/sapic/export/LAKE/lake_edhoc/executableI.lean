import Distribution.examples.sapic.export.LAKE.lake_edhoc.Replay.executableI
import TamarinDyLean.SemanticsHolds

/-- `edhoc.executableI` of `examples/sapic/export/LAKE/lake-edhoc.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.LAKE.lake_edhoc.executableI.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.edhoc.deep _root_.edhoc.executableI.deep :=
  edhoc.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.LAKE.lake_edhoc.executableI.holds via edhoc.Replay.proof
