import Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.BeyondASModifiedRPCAutoSrcProofs
import Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ModifiedAndrewSecureRPC.injectiveagreement_B` of `examples/features/auto-sources/spore/AS_Modified_RPC.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.injectiveagreement_B.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ModifiedAndrewSecureRPC.deep _root_.ModifiedAndrewSecureRPC.injectiveagreement_B.deep :=
  fun h => ModifiedAndrewSecureRPC.injectiveagreement_B_refutation (ModifiedAndrewSecureRPC.injectiveagreement_B.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.injectiveagreement_B.fails via ModifiedAndrewSecureRPC.injectiveagreement_B_refutation
