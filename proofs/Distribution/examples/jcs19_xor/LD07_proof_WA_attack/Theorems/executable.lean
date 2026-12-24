import Distribution.examples.jcs19_xor.LD07_proof_WA_attack.Jcs19LD07AgreementExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LD07_WA_attack.executable` of `examples/jcs19-xor/LD07_proof-WA-attack.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs19_xor.LD07_proof_WA_attack.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LD07_WA_attack.deep _root_.LD07_WA_attack.executable.deep :=
  LD07_WA_attack.Replay.executable_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs19_xor.LD07_proof_WA_attack.executable.holds via LD07_WA_attack.Replay.executable_proof
