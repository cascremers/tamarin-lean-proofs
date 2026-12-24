import Distribution.examples.csf18_xor.LAK06_state_attack_nonInjectiveAgreementReader.Csf18XorLak06StateReaderExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LAK06_state_attack_niagree_Reader.executable` of `examples/csf18-xor/LAK06_state_attack-nonInjectiveAgreementReader.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf18_xor.LAK06_state_attack_nonInjectiveAgreementReader.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06_state_attack_niagree_Reader.deep _root_.LAK06_state_attack_niagree_Reader.executable.deep :=
  LAK06_state_attack_niagree_Reader.Replay.executable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf18_xor.LAK06_state_attack_nonInjectiveAgreementReader.executable.holds via LAK06_state_attack_niagree_Reader.Replay.executable_proof
