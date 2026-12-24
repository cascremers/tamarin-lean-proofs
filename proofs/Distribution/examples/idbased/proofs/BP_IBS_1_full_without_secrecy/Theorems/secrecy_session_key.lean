import Distribution.examples.idbased.proofs.BP_IBS_1_full_without_secrecy.IdBasedPrintedIBS1SessionSecrecyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_1__BPIBS_1_ORACLE_auth_4004.secrecy_session_key` of `examples/idbased/proofs/BP_IBS_1_full-without-secrecy.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_1_full_without_secrecy.secrecy_session_key.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_1__BPIBS_1_ORACLE_auth_4004.deep _root_.BP_IBS_1__BPIBS_1_ORACLE_auth_4004.secrecy_session_key.deep :=
  BP_IBS_1__BPIBS_1_ORACLE_auth_4004.secrecy_session_key_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_1_full_without_secrecy.secrecy_session_key.holds via BP_IBS_1__BPIBS_1_ORACLE_auth_4004.secrecy_session_key_proof
