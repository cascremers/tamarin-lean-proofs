import Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.without_invent_restriction.Replay.lplus_notlminus_ex
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WithoutInEventRestriction.lplus_notlminus_ex` of `examples/sapic/not-suitable-for-regression/feature-inevent-restriction/without-invent-restriction.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.without_invent_restriction.lplus_notlminus_ex.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WithoutInEventRestriction.deep _root_.WithoutInEventRestriction.lplus_notlminus_ex.deep :=
  WithoutInEventRestriction.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.without_invent_restriction.lplus_notlminus_ex.holds via WithoutInEventRestriction.Replay.proof
