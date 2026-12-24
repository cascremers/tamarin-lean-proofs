import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.DaaSignBsnMultiplePkesProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TPM_DAA_JoinSign_withFix_BSN.auto_verify_multiple_pkes` of `examples/asiaccs20-eccDAA/SIGN/TPM_DAA_JoinSign_withFix_BSN.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.auto_verify_multiple_pkes.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TPM_DAA_JoinSign_withFix_BSN.deep _root_.TPM_DAA_JoinSign_withFix_BSN.auto_verify_multiple_pkes.deep :=
  TPM_DAA_JoinSign_withFix_BSN.Replay.auto_verify_multiple_pkes_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.auto_verify_multiple_pkes.holds via TPM_DAA_JoinSign_withFix_BSN.Replay.auto_verify_multiple_pkes_proof
