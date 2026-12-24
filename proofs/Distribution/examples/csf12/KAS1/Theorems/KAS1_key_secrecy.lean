import Distribution.examples.csf12.KAS1.Proofs
import Distribution.examples.csf12.KAS1.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `KAS1.KAS1_key_secrecy` of `examples/csf12/KAS1.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf12.KAS1.KAS1_key_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.KAS1.deep _root_.KAS1.KAS1_key_secrecy.deep :=
  KAS1.KAS1_key_secrecy.semantics_iff.2 KAS1.KAS1_key_secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf12.KAS1.KAS1_key_secrecy.holds via KAS1.KAS1_key_secrecy_proof
