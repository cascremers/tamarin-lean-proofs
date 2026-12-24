import Distribution.examples.features.auto_sources.spore.Lowe_AS_Concrete_RPC.Replay.Session_key_honest_setup
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LoweBanConcreteAndrewSecureRPC.Session_key_honest_setup` of `examples/features/auto-sources/spore/Lowe_AS_Concrete_RPC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Lowe_AS_Concrete_RPC.Session_key_honest_setup.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LoweBanConcreteAndrewSecureRPC.deep _root_.LoweBanConcreteAndrewSecureRPC.Session_key_honest_setup.deep :=
  LoweBanConcreteAndrewSecureRPC.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Lowe_AS_Concrete_RPC.Session_key_honest_setup.holds via LoweBanConcreteAndrewSecureRPC.Replay.proof
