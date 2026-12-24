import Distribution.examples.features.auto_sources.spore.Lowe_AS_Concrete_RPC.LoweAsConcreteRPCInjProofs
import Distribution.examples.features.auto_sources.spore.Lowe_AS_Concrete_RPC.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LoweBanConcreteAndrewSecureRPC.injectiveagreement_B` of `examples/features/auto-sources/spore/Lowe_AS_Concrete_RPC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Lowe_AS_Concrete_RPC.injectiveagreement_B.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LoweBanConcreteAndrewSecureRPC.deep _root_.LoweBanConcreteAndrewSecureRPC.injectiveagreement_B.deep :=
  LoweBanConcreteAndrewSecureRPC.injectiveagreement_B.semantics_iff.2 LoweBanConcreteAndrewSecureRPC.injectiveagreement_B_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Lowe_AS_Concrete_RPC.injectiveagreement_B.holds via LoweBanConcreteAndrewSecureRPC.injectiveagreement_B_proof
