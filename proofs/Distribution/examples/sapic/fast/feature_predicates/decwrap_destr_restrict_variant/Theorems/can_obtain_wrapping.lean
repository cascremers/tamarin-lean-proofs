import Distribution.examples.sapic.fast.feature_predicates.decwrap_destr_restrict_variant.Replay.can_obtain_wrapping
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DecWrapDestr.can_obtain_wrapping` of `examples/sapic/fast/feature-predicates/decwrap-destr-restrict-variant.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_predicates.decwrap_destr_restrict_variant.can_obtain_wrapping.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DecWrapDestr.deep _root_.DecWrapDestr.can_obtain_wrapping.deep :=
  DecWrapDestr.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_predicates.decwrap_destr_restrict_variant.can_obtain_wrapping.holds via DecWrapDestr.Replay.proof
