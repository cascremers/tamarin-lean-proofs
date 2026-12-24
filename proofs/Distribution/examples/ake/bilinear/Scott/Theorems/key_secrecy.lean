import Distribution.examples.ake.bilinear.Scott.Proofs
import Distribution.examples.ake.bilinear.Scott.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Scott.key_secrecy` of `examples/ake/bilinear/Scott.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ake.bilinear.Scott.key_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Scott.deep _root_.Scott.key_secrecy.deep :=
  Scott.key_secrecy.semantics_iff.2 Scott.key_secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.ake.bilinear.Scott.key_secrecy.holds via Scott.key_secrecy_proof
