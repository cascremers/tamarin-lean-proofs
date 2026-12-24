import Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.without_invent_restriction.Replay.lplus_lminus_all
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WithoutInEventRestriction.lplus_lminus_all` of `examples/sapic/not-suitable-for-regression/feature-inevent-restriction/without-invent-restriction.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.without_invent_restriction.lplus_lminus_all.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WithoutInEventRestriction.deep _root_.WithoutInEventRestriction.lplus_lminus_all.deep :=
  WithoutInEventRestriction.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.without_invent_restriction.lplus_lminus_all.fails via WithoutInEventRestriction.Replay.refutation
