import Distribution.examples.idbased.badIBSmodeling_BPIBS_4_simplified.IdBasedIBSSimplifiedAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_BPIBS_4.weakagreementInitiatorNoSignReveal` of `examples/idbased/badIBSmodeling_BPIBS-4-simplified.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.badIBSmodeling_BPIBS_4_simplified.weakagreementInitiatorNoSignReveal.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_BPIBS_4.deep _root_.BP_IBS_BPIBS_4.weakagreementInitiatorNoSignReveal.deep :=
  BP_IBS_BPIBS_4.ForgeAttack.weakagreementInitiatorNoSignReveal_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.badIBSmodeling_BPIBS_4_simplified.weakagreementInitiatorNoSignReveal.fails via BP_IBS_BPIBS_4.ForgeAttack.weakagreementInitiatorNoSignReveal_refutation
