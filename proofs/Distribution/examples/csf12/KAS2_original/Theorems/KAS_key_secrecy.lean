import Distribution.examples.csf12.KAS2_original.Proofs
import Distribution.examples.csf12.KAS2_original.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `KAS2_original.KAS_key_secrecy` of `examples/csf12/KAS2_original.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf12.KAS2_original.KAS_key_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.KAS2_original.deep _root_.KAS2_original.KAS_key_secrecy.deep :=
  KAS2_original.KAS_key_secrecy.semantics_iff.2 KAS2_original.KAS_key_secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf12.KAS2_original.KAS_key_secrecy.holds via KAS2_original.KAS_key_secrecy_proof
