import Distribution.examples.jcs19_xor.LD07.BeyondXorLD07Proofs
import Distribution.examples.jcs19_xor.LD07.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LD07.helping_keys_disjoint_OutX` of `examples/jcs19-xor/LD07.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs19_xor.LD07.helping_keys_disjoint_OutX.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LD07.deep _root_.LD07.helping_keys_disjoint_OutX.deep :=
  LD07.helping_keys_disjoint_OutX.semantics_iff.2 LD07.helping_keys_disjoint_OutX_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs19_xor.LD07.helping_keys_disjoint_OutX.holds via LD07.helping_keys_disjoint_OutX_proof
