import Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.without_invent_restriction.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WithoutInEventRestriction.lplus_lminus_ex` of `examples/sapic/not-suitable-for-regression/feature-inevent-restriction/without-invent-restriction.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.without_invent_restriction.lplus_lminus_ex.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WithoutInEventRestriction.deep _root_.WithoutInEventRestriction.lplus_lminus_ex.deep :=
  WithoutInEventRestriction.lplus_lminus_ex_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.without_invent_restriction.lplus_lminus_ex.fails via WithoutInEventRestriction.lplus_lminus_ex_refutation
