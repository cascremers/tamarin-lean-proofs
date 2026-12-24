import External.ssi_reference.ss_theory.helper_authorization_check_implies_resolution
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Reference_SSI.helper_authorization_check_implies_resolution` of `corpus-large/ssi-reference/ss_theory.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ssi_reference.ss_theory.helper_authorization_check_implies_resolution.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Reference_SSI.deep _root_.Reference_SSI.helper_authorization_check_implies_resolution.deep :=
  Reference_SSI.helper_authorization_check_implies_resolution.proof
#semantics_holds_axioms TamarinProofs.Large.ssi_reference.ss_theory.helper_authorization_check_implies_resolution.holds via Reference_SSI.helper_authorization_check_implies_resolution.proof
