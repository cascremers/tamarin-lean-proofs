import Distribution.examples.features.auto_sources.tamarin_repo.loops.Minimal_Typing_Example_without_SL.Proofs
import Distribution.examples.features.auto_sources.tamarin_repo.loops.Minimal_Typing_Example_without_SL.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Minimal_Typing_Example.Responder_secrecy` of `examples/features/auto-sources/tamarin-repo/loops/Minimal_Typing_Example-without-SL.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.loops.Minimal_Typing_Example_without_SL.Responder_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Minimal_Typing_Example.deep _root_.Minimal_Typing_Example.Responder_secrecy.deep :=
  Minimal_Typing_Example.Responder_secrecy.semantics_iff.2 Minimal_Typing_Example.Responder_secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.loops.Minimal_Typing_Example_without_SL.Responder_secrecy.holds via Minimal_Typing_Example.Responder_secrecy_proof
