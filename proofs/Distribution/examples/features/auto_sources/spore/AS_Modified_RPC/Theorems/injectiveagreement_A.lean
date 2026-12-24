import Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.ModifiedAndrewRpcInitiatorInjectiveProofs
import Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ModifiedAndrewSecureRPC.injectiveagreement_A` of `examples/features/auto-sources/spore/AS_Modified_RPC.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.injectiveagreement_A.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ModifiedAndrewSecureRPC.deep _root_.ModifiedAndrewSecureRPC.injectiveagreement_A.deep :=
  fun h => ModifiedAndrewSecureRPC.injectiveagreement_A_refutation (ModifiedAndrewSecureRPC.injectiveagreement_A.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.injectiveagreement_A.fails via ModifiedAndrewSecureRPC.injectiveagreement_A_refutation
