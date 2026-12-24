import Distribution.examples.csf12.JKL_TS2_2008_KI_wPFS.Proofs
import Distribution.examples.csf12.JKL_TS2_2008_KI_wPFS.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `JKL_TS2_2008_KI_wPFS.JKL2008_2_responder_key` of `examples/csf12/JKL_TS2_2008_KI_wPFS.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf12.JKL_TS2_2008_KI_wPFS.JKL2008_2_responder_key.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.JKL_TS2_2008_KI_wPFS.deep _root_.JKL_TS2_2008_KI_wPFS.JKL2008_2_responder_key.deep :=
  JKL_TS2_2008_KI_wPFS.JKL2008_2_responder_key.semantics_iff.2 JKL_TS2_2008_KI_wPFS.JKL2008_2_responder_key_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf12.JKL_TS2_2008_KI_wPFS.JKL2008_2_responder_key.holds via JKL_TS2_2008_KI_wPFS.JKL2008_2_responder_key_proof
