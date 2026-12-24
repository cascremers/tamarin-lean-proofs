import Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.LakeEdhocDhR2Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `edhoc.executableR2` of `examples/sapic/export/LAKE/lake-edhoc-DHmode-FS-KCI.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.executableR2.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.edhoc.deep _root_.edhoc.executableR2.deep :=
  edhoc.Replay.executableR2_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.executableR2.holds via edhoc.Replay.executableR2_proof
