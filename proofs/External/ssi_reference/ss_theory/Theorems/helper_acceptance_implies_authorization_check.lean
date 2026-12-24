import External.ssi_reference.ss_theory.helper_acceptance_implies_authorization_check
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Reference_SSI.helper_acceptance_implies_authorization_check` of `corpus-large/ssi-reference/ss_theory.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ssi_reference.ss_theory.helper_acceptance_implies_authorization_check.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Reference_SSI.deep _root_.Reference_SSI.helper_acceptance_implies_authorization_check.deep :=
  Reference_SSI.helper_acceptance_implies_authorization_check.proof
#semantics_holds_axioms TamarinProofs.Large.ssi_reference.ss_theory.helper_acceptance_implies_authorization_check.holds via Reference_SSI.helper_acceptance_implies_authorization_check.proof
