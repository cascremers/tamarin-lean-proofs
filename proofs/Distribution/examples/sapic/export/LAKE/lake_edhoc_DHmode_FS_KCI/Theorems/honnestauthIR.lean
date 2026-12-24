import Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.EdhocInitiatorAuthenticationProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `edhoc.honnestauthIR` of `examples/sapic/export/LAKE/lake-edhoc-DHmode-FS-KCI.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.honnestauthIR.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.edhoc.deep _root_.edhoc.honnestauthIR.deep :=
  edhoc.honnestauthIR_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.honnestauthIR.holds via edhoc.honnestauthIR_proof
