import Distribution.examples.idbased.proofs.BP_IBS_0_full_without_secrecy.IdBasedPrintedIBS0ExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_0__BPIBS_0_ORACLE_auth_4005.executability_lemma` of `examples/idbased/proofs/BP_IBS_0_full-without-secrecy.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_0_full_without_secrecy.executability_lemma.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_0__BPIBS_0_ORACLE_auth_4005.deep _root_.BP_IBS_0__BPIBS_0_ORACLE_auth_4005.executability_lemma.deep :=
  BP_IBS_0__BPIBS_0_ORACLE_auth_4005.Replay.executability_lemma_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_0_full_without_secrecy.executability_lemma.holds via BP_IBS_0__BPIBS_0_ORACLE_auth_4005.Replay.executability_lemma_proof
