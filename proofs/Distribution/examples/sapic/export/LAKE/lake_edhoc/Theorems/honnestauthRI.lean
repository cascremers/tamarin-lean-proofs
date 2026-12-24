import Distribution.examples.sapic.export.LAKE.lake_edhoc.Proofs
import Distribution.examples.sapic.export.LAKE.lake_edhoc.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `edhoc.honnestauthRI` of `examples/sapic/export/LAKE/lake-edhoc.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.LAKE.lake_edhoc.honnestauthRI.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.edhoc.deep _root_.edhoc.honnestauthRI.deep :=
  edhoc.honnestauthRI.semantics_iff.2 edhoc.honnestauthRI_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.LAKE.lake_edhoc.honnestauthRI.holds via edhoc.honnestauthRI_proof
