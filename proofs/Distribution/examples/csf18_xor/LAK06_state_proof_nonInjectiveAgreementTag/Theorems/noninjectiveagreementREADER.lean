import Distribution.examples.csf18_xor.LAK06_state_proof_nonInjectiveAgreementTag.Replay.noninjectiveagreementREADER
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LAK06_state_proof_niagreeTag.noninjectiveagreementREADER` of `examples/csf18-xor/LAK06_state_proof-nonInjectiveAgreementTag.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf18_xor.LAK06_state_proof_nonInjectiveAgreementTag.noninjectiveagreementREADER.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06_state_proof_niagreeTag.deep _root_.LAK06_state_proof_niagreeTag.noninjectiveagreementREADER.deep :=
  LAK06_state_proof_niagreeTag.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf18_xor.LAK06_state_proof_nonInjectiveAgreementTag.noninjectiveagreementREADER.fails via LAK06_state_proof_niagreeTag.Replay.refutation
