import Distribution.examples.csf18_xor.LAK06_state.XorLAK06StateCsf18
import Generated.Correspondence.Distribution.examples.csf18_xor.LAK06_state.XorLAK06StateCsf18
import Distribution.examples.features.macros.MacroWithTacticLAK06_state.Replay.noninjectiveagreementREADER

namespace LAK06_state

/-- After converting the archived statement to its source semantics, the
reader proposition is definitionally equal to the audited macro variant. -/
theorem noninjectiveagreementREADER_refutation : ¬ noninjectiveagreementREADER := by
  intro valid
  exact MacroWithTacticLAK06_state.Replay.refutation (noninjectiveagreementREADER.semantics_iff.mpr valid)
end LAK06_state
