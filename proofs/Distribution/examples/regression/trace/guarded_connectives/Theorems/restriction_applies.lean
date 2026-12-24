import Distribution.examples.regression.trace.guarded_connectives.Proofs
import Distribution.examples.regression.trace.guarded_connectives.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `GuardedConnectives.restriction_applies` of `examples/regression/trace/guarded-connectives.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.guarded_connectives.restriction_applies.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.GuardedConnectives.deep _root_.GuardedConnectives.restriction_applies.deep :=
  GuardedConnectives.restriction_applies.semantics_iff.2 GuardedConnectives.restriction_applies_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.guarded_connectives.restriction_applies.holds via GuardedConnectives.restriction_applies_proof
