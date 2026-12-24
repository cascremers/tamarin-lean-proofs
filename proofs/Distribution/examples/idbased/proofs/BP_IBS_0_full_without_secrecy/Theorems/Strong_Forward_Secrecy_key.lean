import Distribution.examples.idbased.proofs.BP_IBS_0_full_without_secrecy.IdBasedPrintedIBS0RedirectProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_0__BPIBS_0_ORACLE_auth_4005.Strong_Forward_Secrecy_key` of `examples/idbased/proofs/BP_IBS_0_full-without-secrecy.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_0_full_without_secrecy.Strong_Forward_Secrecy_key.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_0__BPIBS_0_ORACLE_auth_4005.deep _root_.BP_IBS_0__BPIBS_0_ORACLE_auth_4005.Strong_Forward_Secrecy_key.deep :=
  BP_IBS_0__BPIBS_0_ORACLE_auth_4005.Redirect.Strong_Forward_Secrecy_key_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_0_full_without_secrecy.Strong_Forward_Secrecy_key.fails via BP_IBS_0__BPIBS_0_ORACLE_auth_4005.Redirect.Strong_Forward_Secrecy_key_refutation
