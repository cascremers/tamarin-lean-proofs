import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.DaaSignBsnUnforgeableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TPM_DAA_JoinSign_withFix_BSN.oracle_SP3_Unforgeability` of `examples/asiaccs20-eccDAA/SIGN/TPM_DAA_JoinSign_withFix_BSN.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.oracle_SP3_Unforgeability.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TPM_DAA_JoinSign_withFix_BSN.deep _root_.TPM_DAA_JoinSign_withFix_BSN.oracle_SP3_Unforgeability.deep :=
  TPM_DAA_JoinSign_withFix_BSN.oracle_SP3_Unforgeability_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.oracle_SP3_Unforgeability.holds via TPM_DAA_JoinSign_withFix_BSN.oracle_SP3_Unforgeability_proof
