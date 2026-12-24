import Distribution.examples.features.auto_sources.spore.AS_Concrete_RPC.Replay.Session_key_honest_setup
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BanConcreteAndrewSecureRPC.Session_key_honest_setup` of `examples/features/auto-sources/spore/AS_Concrete_RPC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_Concrete_RPC.Session_key_honest_setup.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BanConcreteAndrewSecureRPC.deep _root_.BanConcreteAndrewSecureRPC.Session_key_honest_setup.deep :=
  BanConcreteAndrewSecureRPC.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_Concrete_RPC.Session_key_honest_setup.holds via BanConcreteAndrewSecureRPC.Replay.proof
