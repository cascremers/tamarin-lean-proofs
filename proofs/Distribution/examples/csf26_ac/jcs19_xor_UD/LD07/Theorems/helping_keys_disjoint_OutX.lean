import Distribution.examples.csf26_ac.jcs19_xor_UD.LD07.BeyondACXorLD07Proofs
import Distribution.examples.csf26_ac.jcs19_xor_UD.LD07.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LD07.helping_keys_disjoint_OutX` of `examples/csf26-ac/jcs19-xor-UD/LD07.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LD07.helping_keys_disjoint_OutX.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LD07.deep _root_.LD07.helping_keys_disjoint_OutX.deep :=
  LD07.helping_keys_disjoint_OutX.semantics_iff.2 LD07.helping_keys_disjoint_OutX_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf26_ac.jcs19_xor_UD.LD07.helping_keys_disjoint_OutX.holds via LD07.helping_keys_disjoint_OutX_proof
