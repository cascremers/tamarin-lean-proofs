import Distribution.examples.sapic.fast.Yubikey.Yubikey.SapicSYubikeyProofs
import Distribution.examples.sapic.fast.Yubikey.Yubikey.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Yubikey.init_server` of `examples/sapic/fast/Yubikey/Yubikey.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.Yubikey.Yubikey.init_server.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Yubikey.deep _root_.Yubikey.init_server.deep :=
  Yubikey.init_server.semantics_iff.2 Yubikey.init_server_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.Yubikey.Yubikey.init_server.holds via Yubikey.init_server_proof
