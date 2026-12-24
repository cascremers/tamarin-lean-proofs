import Distribution.examples.loops.Minimal_Typing_Example.Proofs
import Distribution.examples.loops.Minimal_Typing_Example.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.loops.Minimal_Typing_Example.Proofs` as statements of Tamarin's trace semantics (D402). -/

/-- `Minimal_Typing_Example.Responder_secrecy` of `examples/features/auto-sources/tamarin-repo/loops/Minimal_Typing_Example.spthy`, `examples/loops/Minimal_Typing_Example.spthy` holds in Tamarin's trace semantics. -/
theorem Minimal_Typing_Example.Responder_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV Minimal_Typing_Example.deep Minimal_Typing_Example.Responder_secrecy.deep :=
  Minimal_Typing_Example.Responder_secrecy.semantics_iff.2 Minimal_Typing_Example.Responder_secrecy_proof
#semantics_holds_axioms Minimal_Typing_Example.Responder_secrecy.holds via Minimal_Typing_Example.Responder_secrecy_proof
