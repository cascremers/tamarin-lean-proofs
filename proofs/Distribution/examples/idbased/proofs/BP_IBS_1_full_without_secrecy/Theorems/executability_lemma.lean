import Distribution.examples.idbased.proofs.BP_IBS_1_full_without_secrecy.IdBasedPrintedIBS1ExecutableProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_1__BPIBS_1_ORACLE_auth_4004.executability_lemma` of `examples/idbased/proofs/BP_IBS_1_full-without-secrecy.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_1_full_without_secrecy.executability_lemma.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_1__BPIBS_1_ORACLE_auth_4004.deep _root_.BP_IBS_1__BPIBS_1_ORACLE_auth_4004.executability_lemma.deep :=
  BP_IBS_1__BPIBS_1_ORACLE_auth_4004.Replay.executability_lemma_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_1_full_without_secrecy.executability_lemma.holds via BP_IBS_1__BPIBS_1_ORACLE_auth_4004.Replay.executability_lemma_proof
