import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_noBSN.Replay.oracle_correctness_join_only
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TPM_DAA_JoinSign_withFix_NoBSN.oracle_correctness_join_only` of `examples/asiaccs20-eccDAA/SIGN/TPM_DAA_JoinSign_withFix_noBSN.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_noBSN.oracle_correctness_join_only.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TPM_DAA_JoinSign_withFix_NoBSN.deep _root_.TPM_DAA_JoinSign_withFix_NoBSN.oracle_correctness_join_only.deep :=
  TPM_DAA_JoinSign_withFix_NoBSN.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_noBSN.oracle_correctness_join_only.holds via TPM_DAA_JoinSign_withFix_NoBSN.Replay.proof
