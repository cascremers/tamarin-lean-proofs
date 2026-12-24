import Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.with_inevent_restriction.Replay.lplus_notlminus_all
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WithInEventRestriction.lplus_notlminus_all` of `examples/sapic/not-suitable-for-regression/feature-inevent-restriction/with-inevent-restriction.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.with_inevent_restriction.lplus_notlminus_all.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WithInEventRestriction.deep _root_.WithInEventRestriction.lplus_notlminus_all.deep :=
  WithInEventRestriction.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.with_inevent_restriction.lplus_notlminus_all.fails via WithInEventRestriction.Replay.refutation
