import Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.Replay.auto_verify_multiple_pkes
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TPM_DAA_JoinQuote_with_fix_noBSN.auto_verify_multiple_pkes` of `examples/asiaccs20-eccDAA/QUOTE/TPM_DAA_JoinQuotePCR_with_fix_noBSN.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.auto_verify_multiple_pkes.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TPM_DAA_JoinQuote_with_fix_noBSN.deep _root_.TPM_DAA_JoinQuote_with_fix_noBSN.auto_verify_multiple_pkes.deep :=
  TPM_DAA_JoinQuote_with_fix_noBSN.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.asiaccs20_eccDAA.QUOTE.TPM_DAA_JoinQuotePCR_with_fix_noBSN.auto_verify_multiple_pkes.holds via TPM_DAA_JoinQuote_with_fix_noBSN.Replay.proof
