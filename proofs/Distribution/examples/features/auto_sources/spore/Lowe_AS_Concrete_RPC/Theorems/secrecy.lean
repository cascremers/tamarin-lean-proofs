import Distribution.examples.features.auto_sources.spore.Lowe_AS_Concrete_RPC.LoweAsConcreteRPCProofs
import Distribution.examples.features.auto_sources.spore.Lowe_AS_Concrete_RPC.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LoweBanConcreteAndrewSecureRPC.secrecy` of `examples/features/auto-sources/spore/Lowe_AS_Concrete_RPC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Lowe_AS_Concrete_RPC.secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LoweBanConcreteAndrewSecureRPC.deep _root_.LoweBanConcreteAndrewSecureRPC.secrecy.deep :=
  LoweBanConcreteAndrewSecureRPC.secrecy.semantics_iff.2 LoweBanConcreteAndrewSecureRPC.secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Lowe_AS_Concrete_RPC.secrecy.holds via LoweBanConcreteAndrewSecureRPC.secrecy_proof
