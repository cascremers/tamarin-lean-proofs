import Distribution.examples.idbased.BP_IBS_0.IdBasedIBS0InitiatorProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_0.weakagreementInitiatorNoSignReveal` of `examples/idbased/BP_IBS_0.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.BP_IBS_0.weakagreementInitiatorNoSignReveal.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_0.deep _root_.BP_IBS_0.weakagreementInitiatorNoSignReveal.deep :=
  BP_IBS_0.Initiator.At14.weakagreementInitiatorNoSignReveal_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.BP_IBS_0.weakagreementInitiatorNoSignReveal.fails via BP_IBS_0.Initiator.At14.weakagreementInitiatorNoSignReveal_refutation
