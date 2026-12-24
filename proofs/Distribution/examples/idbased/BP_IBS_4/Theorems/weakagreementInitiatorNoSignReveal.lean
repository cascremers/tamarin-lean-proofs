import Distribution.examples.idbased.BP_IBS_4.IdBasedIBS4WeakagreementInitiatorProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_4.weakagreementInitiatorNoSignReveal` of `examples/idbased/BP_IBS_4.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_IBS_4.weakagreementInitiatorNoSignReveal.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_4.deep _root_.BP_IBS_4.weakagreementInitiatorNoSignReveal.deep :=
  BP_IBS_4.weakagreementInitiatorNoSignReveal_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_IBS_4.weakagreementInitiatorNoSignReveal.holds via BP_IBS_4.weakagreementInitiatorNoSignReveal_proof
