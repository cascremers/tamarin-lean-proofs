import Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.LakeEdhocDhIProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `edhoc.executableI` of `examples/sapic/export/LAKE/lake-edhoc-DHmode-FS-KCI.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.executableI.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.edhoc.deep _root_.edhoc.executableI.deep :=
  edhoc.Replay.executableI_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.executableI.holds via edhoc.Replay.executableI_proof
