import Distribution.examples.features.xor.OTYT06.XorOTYT06Proofs
import Distribution.examples.features.xor.OTYT06.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OTYT06.tag_start` of `examples/features/xor/OTYT06.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.xor.OTYT06.tag_start.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTYT06.deep _root_.OTYT06.tag_start.deep :=
  OTYT06.tag_start.semantics_iff.2 OTYT06.tag_start_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.xor.OTYT06.tag_start.holds via OTYT06.tag_start_proof
