import Distribution.examples.idbased.BP_IBS_3.IdBasedIBS3InjectiveInitiatorProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_3.injectiveagreementInitiatorNoSignReveal` of `examples/idbased/BP_IBS_3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_IBS_3.injectiveagreementInitiatorNoSignReveal.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_3.deep _root_.BP_IBS_3.injectiveagreementInitiatorNoSignReveal.deep :=
  BP_IBS_3.injectiveagreementInitiatorNoSignReveal_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_IBS_3.injectiveagreementInitiatorNoSignReveal.holds via BP_IBS_3.injectiveagreementInitiatorNoSignReveal_proof
