import Distribution.examples.features.auto_sources.spore.AS_RPC.AndrewRpcSecrecyProofs
import Distribution.examples.features.auto_sources.spore.AS_RPC.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `AndrewSecureRPC.secrecy` of `examples/features/auto-sources/spore/AS_RPC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_RPC.secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.AndrewSecureRPC.deep _root_.AndrewSecureRPC.secrecy.deep :=
  AndrewSecureRPC.secrecy.semantics_iff.2 AndrewSecureRPC.secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_RPC.secrecy.holds via AndrewSecureRPC.secrecy_proof
