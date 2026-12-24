import Distribution.examples.regression.trace.soundness_sapic_let_match_else.Proofs
import Distribution.examples.regression.trace.soundness_sapic_let_match_else.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SoundnessSapicLetMatchElse.matching_pair_never_fails` of `examples/regression/trace/soundness-sapic-let-match-else.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_let_match_else.matching_pair_never_fails.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SoundnessSapicLetMatchElse.deep _root_.SoundnessSapicLetMatchElse.matching_pair_never_fails.deep :=
  SoundnessSapicLetMatchElse.matching_pair_never_fails.semantics_iff.2 SoundnessSapicLetMatchElse.matching_pair_never_fails_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.soundness_sapic_let_match_else.matching_pair_never_fails.holds via SoundnessSapicLetMatchElse.matching_pair_never_fails_proof
