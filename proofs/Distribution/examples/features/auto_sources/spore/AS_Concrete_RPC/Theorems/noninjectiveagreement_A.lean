import Distribution.examples.features.auto_sources.spore.AS_Concrete_RPC.Replay.noninjectiveagreement_A
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BanConcreteAndrewSecureRPC.noninjectiveagreement_A` of `examples/features/auto-sources/spore/AS_Concrete_RPC.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_Concrete_RPC.noninjectiveagreement_A.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BanConcreteAndrewSecureRPC.deep _root_.BanConcreteAndrewSecureRPC.noninjectiveagreement_A.deep :=
  BanConcreteAndrewSecureRPC.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_Concrete_RPC.noninjectiveagreement_A.fails via BanConcreteAndrewSecureRPC.Replay.refutation
