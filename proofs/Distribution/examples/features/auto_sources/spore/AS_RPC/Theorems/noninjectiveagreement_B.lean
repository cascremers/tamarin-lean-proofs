import Distribution.examples.features.auto_sources.spore.AS_RPC.Replay.noninjectiveagreement_B
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `AndrewSecureRPC.noninjectiveagreement_B` of `examples/features/auto-sources/spore/AS_RPC.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_RPC.noninjectiveagreement_B.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.AndrewSecureRPC.deep _root_.AndrewSecureRPC.noninjectiveagreement_B.deep :=
  AndrewSecureRPC.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_RPC.noninjectiveagreement_B.fails via AndrewSecureRPC.Replay.refutation
