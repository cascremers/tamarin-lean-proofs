import Distribution.examples.features.auto_sources.spore.AS_Concrete_RPC.Proofs
import Distribution.examples.features.auto_sources.spore.AS_Concrete_RPC.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BanConcreteAndrewSecureRPC.secrecy` of `examples/features/auto-sources/spore/AS_Concrete_RPC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_Concrete_RPC.secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BanConcreteAndrewSecureRPC.deep _root_.BanConcreteAndrewSecureRPC.secrecy.deep :=
  BanConcreteAndrewSecureRPC.secrecy.semantics_iff.2 BanConcreteAndrewSecureRPC.secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_Concrete_RPC.secrecy.holds via BanConcreteAndrewSecureRPC.secrecy_proof
