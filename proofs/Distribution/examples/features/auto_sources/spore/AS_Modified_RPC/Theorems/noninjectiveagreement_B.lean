import Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.BeyondASModifiedRPCAutoSrcProofs
import Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `ModifiedAndrewSecureRPC.noninjectiveagreement_B` of `examples/features/auto-sources/spore/AS_Modified_RPC.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.noninjectiveagreement_B.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.ModifiedAndrewSecureRPC.deep _root_.ModifiedAndrewSecureRPC.noninjectiveagreement_B.deep :=
  fun h => ModifiedAndrewSecureRPC.noninjectiveagreement_B_refutation (ModifiedAndrewSecureRPC.noninjectiveagreement_B.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_Modified_RPC.noninjectiveagreement_B.fails via ModifiedAndrewSecureRPC.noninjectiveagreement_B_refutation
