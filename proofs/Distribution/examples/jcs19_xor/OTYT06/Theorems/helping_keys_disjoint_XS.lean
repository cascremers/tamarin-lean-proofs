import Distribution.examples.jcs19_xor.OTYT06.XorOTYT06Jcs19Proofs
import Distribution.examples.jcs19_xor.OTYT06.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OTYT06.helping_keys_disjoint_XS` of `examples/jcs19-xor/OTYT06.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs19_xor.OTYT06.helping_keys_disjoint_XS.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTYT06.deep _root_.OTYT06.helping_keys_disjoint_XS.deep :=
  OTYT06.helping_keys_disjoint_XS.semantics_iff.2 OTYT06.helping_keys_disjoint_XS_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs19_xor.OTYT06.helping_keys_disjoint_XS.holds via OTYT06.helping_keys_disjoint_XS_proof
