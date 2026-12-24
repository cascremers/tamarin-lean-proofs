import Distribution.examples.loops.JCS12_Typing_Example.Proofs
import Generated.Correspondence.Distribution.examples.loops.JCS12_Typing_Example.Theory
import TamarinDyLean.SemanticsHolds

/-- `JCS12_Typing_Example.Client_session_key_secrecy` of `examples/loops/JCS12_Typing_Example.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.loops.JCS12_Typing_Example.Client_session_key_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.JCS12_Typing_Example.deep _root_.JCS12_Typing_Example.Client_session_key_secrecy.deep :=
  JCS12_Typing_Example.Client_session_key_secrecy.semantics_iff.2 JCS12_Typing_Example.Client_session_key_secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.loops.JCS12_Typing_Example.Client_session_key_secrecy.holds via JCS12_Typing_Example.Client_session_key_secrecy_proof
