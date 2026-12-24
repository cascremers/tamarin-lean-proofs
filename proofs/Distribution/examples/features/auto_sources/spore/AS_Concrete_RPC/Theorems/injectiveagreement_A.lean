import Distribution.examples.features.auto_sources.spore.AS_Concrete_RPC.Replay.injectiveagreement_A
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BanConcreteAndrewSecureRPC.injectiveagreement_A` of `examples/features/auto-sources/spore/AS_Concrete_RPC.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_Concrete_RPC.injectiveagreement_A.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BanConcreteAndrewSecureRPC.deep _root_.BanConcreteAndrewSecureRPC.injectiveagreement_A.deep :=
  BanConcreteAndrewSecureRPC.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.AS_Concrete_RPC.injectiveagreement_A.fails via BanConcreteAndrewSecureRPC.Replay.refutation
