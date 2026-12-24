import Distribution.examples.sapic.fast.feature_predicates.decwrap_destr_restrict_variant.Proofs
import Distribution.examples.sapic.fast.feature_predicates.decwrap_destr_restrict_variant.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DecWrapDestr.cannot_obtain_key` of `examples/sapic/fast/feature-predicates/decwrap-destr-restrict-variant.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.feature_predicates.decwrap_destr_restrict_variant.cannot_obtain_key.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DecWrapDestr.deep _root_.DecWrapDestr.cannot_obtain_key.deep :=
  DecWrapDestr.cannot_obtain_key.semantics_iff.2 DecWrapDestr.cannot_obtain_key_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.feature_predicates.decwrap_destr_restrict_variant.cannot_obtain_key.holds via DecWrapDestr.cannot_obtain_key_proof
