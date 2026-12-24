import Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.BeyondACXorOTYT06Proofs
import Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `OTYT06.helping_keys_disjoint_DD` of `examples/csf26-ac/jcs19-xor-UD/OTYT06.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.helping_keys_disjoint_DD.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.OTYT06.deep _root_.OTYT06.helping_keys_disjoint_DD.deep :=
  OTYT06.helping_keys_disjoint_DD.semantics_iff.2 OTYT06.helping_keys_disjoint_DD_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.helping_keys_disjoint_DD.holds via OTYT06.helping_keys_disjoint_DD_proof
