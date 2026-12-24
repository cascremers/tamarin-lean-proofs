import Distribution.examples.jcs19_xor.LD07.XorLD07Proofs
import Distribution.examples.jcs19_xor.LD07.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LD07.helping_keys_disjoint_XS` of `examples/jcs19-xor/LD07.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs19_xor.LD07.helping_keys_disjoint_XS.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LD07.deep _root_.LD07.helping_keys_disjoint_XS.deep :=
  LD07.helping_keys_disjoint_XS.semantics_iff.2 LD07.helping_keys_disjoint_XS_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs19_xor.LD07.helping_keys_disjoint_XS.holds via LD07.helping_keys_disjoint_XS_proof
