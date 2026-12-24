import Distribution.examples.features.auto_sources.spore.AS_RPC.BeyondASRPCAutoSrcProofs
import Distribution.examples.features.auto_sources.spore.AS_RPC.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `AndrewSecureRPC.Session_key_honest_setup` of `examples/features/auto-sources/spore/AS_RPC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_RPC.Session_key_honest_setup.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.AndrewSecureRPC.deep _root_.AndrewSecureRPC.Session_key_honest_setup.deep :=
  AndrewSecureRPC.Session_key_honest_setup.semantics_iff.2 AndrewSecureRPC.Session_key_honest_setup_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_RPC.Session_key_honest_setup.holds via AndrewSecureRPC.Session_key_honest_setup_proof
