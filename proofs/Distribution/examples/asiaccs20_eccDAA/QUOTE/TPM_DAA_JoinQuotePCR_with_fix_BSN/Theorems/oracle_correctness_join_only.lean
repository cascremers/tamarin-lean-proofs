import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_BSN.Replay.oracle_correctness_join_only
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TPM_DAA_JoinQuote_with_fix_BSN.oracle_correctness_join_only` of `examples/asiaccs20-eccDAA/QUOTE/TPM_DAA_JoinQuotePCR_with_fix_BSN.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_BSN.oracle_correctness_join_only.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TPM_DAA_JoinQuote_with_fix_BSN.deep _root_.TPM_DAA_JoinQuote_with_fix_BSN.oracle_correctness_join_only.deep :=
  TPM_DAA_JoinQuote_with_fix_BSN.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_BSN.oracle_correctness_join_only.holds via TPM_DAA_JoinQuote_with_fix_BSN.Replay.proof
