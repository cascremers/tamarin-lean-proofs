import Distribution.examples.related_work.TPM_DKRS_CSF11.TPM_Exclusive_Secrets.Replay.right_reachable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TPM_Exclusive_Secrets.right_reachable` of `examples/related_work/TPM_DKRS_CSF11/TPM_Exclusive_Secrets.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.related_work.TPM_DKRS_CSF11.TPM_Exclusive_Secrets.right_reachable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TPM_Exclusive_Secrets.deep _root_.TPM_Exclusive_Secrets.right_reachable.deep :=
  TPM_Exclusive_Secrets.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.related_work.TPM_DKRS_CSF11.TPM_Exclusive_Secrets.right_reachable.holds via TPM_Exclusive_Secrets.Replay.proof
