import Distribution.examples.sapic.export.LAKE.lake_edhoc.Proofs
import Distribution.examples.sapic.export.LAKE.lake_edhoc.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `edhoc.honnestauthIR` of `examples/sapic/export/LAKE/lake-edhoc.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.export.LAKE.lake_edhoc.honnestauthIR.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.edhoc.deep _root_.edhoc.honnestauthIR.deep :=
  edhoc.honnestauthIR.semantics_iff.2 edhoc.honnestauthIR_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.export.LAKE.lake_edhoc.honnestauthIR.holds via edhoc.honnestauthIR_proof
