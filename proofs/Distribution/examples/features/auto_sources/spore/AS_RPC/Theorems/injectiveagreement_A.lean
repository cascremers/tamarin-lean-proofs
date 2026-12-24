import Distribution.examples.features.auto_sources.spore.AS_RPC.BeyondASRPCAutoSrcProofs
import Distribution.examples.features.auto_sources.spore.AS_RPC.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `AndrewSecureRPC.injectiveagreement_A` of `examples/features/auto-sources/spore/AS_RPC.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_RPC.injectiveagreement_A.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.AndrewSecureRPC.deep _root_.AndrewSecureRPC.injectiveagreement_A.deep :=
  fun h => AndrewSecureRPC.injectiveagreement_A_refutation (AndrewSecureRPC.injectiveagreement_A.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_RPC.injectiveagreement_A.fails via AndrewSecureRPC.injectiveagreement_A_refutation
