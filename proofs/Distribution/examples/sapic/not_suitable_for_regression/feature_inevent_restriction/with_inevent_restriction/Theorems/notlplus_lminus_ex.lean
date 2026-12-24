import Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.with_inevent_restriction.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `WithInEventRestriction.notlplus_lminus_ex` of `examples/sapic/not-suitable-for-regression/feature-inevent-restriction/with-inevent-restriction.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.with_inevent_restriction.notlplus_lminus_ex.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.WithInEventRestriction.deep _root_.WithInEventRestriction.notlplus_lminus_ex.deep :=
  WithInEventRestriction.notlplus_lminus_ex_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.not_suitable_for_regression.feature_inevent_restriction.with_inevent_restriction.notlplus_lminus_ex.holds via WithInEventRestriction.notlplus_lminus_ex_proof
