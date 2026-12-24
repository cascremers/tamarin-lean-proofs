import Distribution.examples.loops.Minimal_Crypto_API.Proofs
import Distribution.examples.loops.Minimal_Crypto_API.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Minimal_Crypto_API.NewKey_secrecy` of `examples/loops/Minimal_Crypto_API.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.loops.Minimal_Crypto_API.NewKey_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Minimal_Crypto_API.deep _root_.Minimal_Crypto_API.NewKey_secrecy.deep :=
  Minimal_Crypto_API.NewKey_secrecy.semantics_iff.2 Minimal_Crypto_API.NewKey_secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.loops.Minimal_Crypto_API.NewKey_secrecy.holds via Minimal_Crypto_API.NewKey_secrecy_proof
