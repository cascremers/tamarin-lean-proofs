import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.DaaSignBsnBindProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TPM_DAA_JoinSign_withFix_BSN.auto_bind_restriction` of `examples/asiaccs20-eccDAA/SIGN/TPM_DAA_JoinSign_withFix_BSN.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.auto_bind_restriction.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TPM_DAA_JoinSign_withFix_BSN.deep _root_.TPM_DAA_JoinSign_withFix_BSN.auto_bind_restriction.deep :=
  TPM_DAA_JoinSign_withFix_BSN.auto_bind_restriction_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.auto_bind_restriction.holds via TPM_DAA_JoinSign_withFix_BSN.auto_bind_restriction_proof
