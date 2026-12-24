import Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.EdhocResponderAuthenticationProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `edhoc.honnestauthRI` of `examples/sapic/export/LAKE/lake-edhoc-DHmode-FS-KCI.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.honnestauthRI.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.edhoc.deep _root_.edhoc.honnestauthRI.deep :=
  edhoc.honnestauthRI_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.honnestauthRI.holds via edhoc.honnestauthRI_proof
