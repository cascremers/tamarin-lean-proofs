import External.ssi_reference.ss_theory.helper_acceptance_has_atomic_valid_status_recheck
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Reference_SSI.helper_acceptance_has_atomic_valid_status_recheck` of `corpus-large/ssi-reference/ss_theory.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ssi_reference.ss_theory.helper_acceptance_has_atomic_valid_status_recheck.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Reference_SSI.deep _root_.Reference_SSI.helper_acceptance_has_atomic_valid_status_recheck.deep :=
  Reference_SSI.helper_acceptance_has_atomic_valid_status_recheck.proof
#semantics_holds_axioms TamarinProofs.Large.ssi_reference.ss_theory.helper_acceptance_has_atomic_valid_status_recheck.holds via Reference_SSI.helper_acceptance_has_atomic_valid_status_recheck.proof
