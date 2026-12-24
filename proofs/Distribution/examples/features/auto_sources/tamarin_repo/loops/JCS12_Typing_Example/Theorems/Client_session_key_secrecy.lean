import Distribution.examples.features.auto_sources.tamarin_repo.loops.JCS12_Typing_Example.Proofs
import Distribution.examples.features.auto_sources.tamarin_repo.loops.JCS12_Typing_Example.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `JCS12_Typing_Example.Client_session_key_secrecy` of `examples/features/auto-sources/tamarin-repo/loops/JCS12_Typing_Example.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.loops.JCS12_Typing_Example.Client_session_key_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.JCS12_Typing_Example.deep _root_.JCS12_Typing_Example.Client_session_key_secrecy.deep :=
  JCS12_Typing_Example.Client_session_key_secrecy.semantics_iff.2 JCS12_Typing_Example.Client_session_key_secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.loops.JCS12_Typing_Example.Client_session_key_secrecy.holds via JCS12_Typing_Example.Client_session_key_secrecy_proof
