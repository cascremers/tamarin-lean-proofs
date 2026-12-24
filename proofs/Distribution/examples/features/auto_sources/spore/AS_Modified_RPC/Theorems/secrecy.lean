import Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.ModifiedAndrewRpcSecrecyProofs
import Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ModifiedAndrewSecureRPC.secrecy` of `examples/features/auto-sources/spore/AS_Modified_RPC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ModifiedAndrewSecureRPC.deep _root_.ModifiedAndrewSecureRPC.secrecy.deep :=
  ModifiedAndrewSecureRPC.secrecy.semantics_iff.2 ModifiedAndrewSecureRPC.key_confidentiality
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.secrecy.holds via ModifiedAndrewSecureRPC.key_confidentiality
