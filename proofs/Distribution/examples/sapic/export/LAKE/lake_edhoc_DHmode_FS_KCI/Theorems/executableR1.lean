import Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.LakeEdhocDhR1Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `edhoc.executableR1` of `examples/sapic/export/LAKE/lake-edhoc-DHmode-FS-KCI.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.executableR1.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.edhoc.deep _root_.edhoc.executableR1.deep :=
  edhoc.Replay.executableR1_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.executableR1.holds via edhoc.Replay.executableR1_proof
