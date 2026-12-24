import Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.BeyondASModifiedRPCAutoSrcProofs
import Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ModifiedAndrewSecureRPC.Session_key_honest_setup` of `examples/features/auto-sources/spore/AS_Modified_RPC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.Session_key_honest_setup.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ModifiedAndrewSecureRPC.deep _root_.ModifiedAndrewSecureRPC.Session_key_honest_setup.deep :=
  ModifiedAndrewSecureRPC.Session_key_honest_setup.semantics_iff.2 ModifiedAndrewSecureRPC.Session_key_honest_setup_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.Session_key_honest_setup.holds via ModifiedAndrewSecureRPC.Session_key_honest_setup_proof
