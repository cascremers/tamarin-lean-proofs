import Distribution.examples.features.auto_sources.spore.Lowe_AS_Concrete_RPC.LoweAsConcreteRPCProofs
import Distribution.examples.features.auto_sources.spore.Lowe_AS_Concrete_RPC.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LoweBanConcreteAndrewSecureRPC.noninjectiveagreement_A` of `examples/features/auto-sources/spore/Lowe_AS_Concrete_RPC.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.spore.Lowe_AS_Concrete_RPC.noninjectiveagreement_A.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LoweBanConcreteAndrewSecureRPC.deep _root_.LoweBanConcreteAndrewSecureRPC.noninjectiveagreement_A.deep :=
  LoweBanConcreteAndrewSecureRPC.noninjectiveagreement_A.semantics_iff.2 LoweBanConcreteAndrewSecureRPC.noninjectiveagreement_A_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.spore.Lowe_AS_Concrete_RPC.noninjectiveagreement_A.holds via LoweBanConcreteAndrewSecureRPC.noninjectiveagreement_A_proof
