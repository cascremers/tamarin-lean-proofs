import Distribution.examples.csf18_xor.LAK06_state_proof_nonInjectiveAgreementTag.Csf18XorLak06StateTagExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LAK06_state_proof_niagreeTag.executable` of `examples/csf18-xor/LAK06_state_proof-nonInjectiveAgreementTag.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf18_xor.LAK06_state_proof_nonInjectiveAgreementTag.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06_state_proof_niagreeTag.deep _root_.LAK06_state_proof_niagreeTag.executable.deep :=
  LAK06_state_proof_niagreeTag.Replay.executable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf18_xor.LAK06_state_proof_nonInjectiveAgreementTag.executable.holds via LAK06_state_proof_niagreeTag.Replay.executable_proof
