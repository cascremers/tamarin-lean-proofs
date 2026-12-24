import Distribution.examples.experiments.JKL_TS2_2008_KI.Proofs
import Distribution.examples.experiments.JKL_TS2_2008_KI.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `JKL_TS2_2008.JKL2008_1_responder_key` of `examples/experiments/JKL_TS2_2008-KI.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.experiments.JKL_TS2_2008_KI.JKL2008_1_responder_key.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.JKL_TS2_2008.deep _root_.JKL_TS2_2008.JKL2008_1_responder_key.deep :=
  JKL_TS2_2008.JKL2008_1_responder_key.semantics_iff.2 JKL_TS2_2008.JKL2008_1_responder_key_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.experiments.JKL_TS2_2008_KI.JKL2008_1_responder_key.holds via JKL_TS2_2008.JKL2008_1_responder_key_proof
