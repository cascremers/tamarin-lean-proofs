import Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.without_invent_restriction.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WithoutInEventRestriction.notlplus_lminus_all` of `examples/sapic/not-suitable-for-regression/feature-inevent-restriction/without-invent-restriction.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.without_invent_restriction.notlplus_lminus_all.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WithoutInEventRestriction.deep _root_.WithoutInEventRestriction.notlplus_lminus_all.deep :=
  WithoutInEventRestriction.notlplus_lminus_all_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.without_invent_restriction.notlplus_lminus_all.holds via WithoutInEventRestriction.notlplus_lminus_all_proof
