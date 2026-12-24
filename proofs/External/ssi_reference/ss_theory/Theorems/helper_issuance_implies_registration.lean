import External.ssi_reference.ss_theory.helper_issuance_implies_registration
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Reference_SSI.helper_issuance_implies_registration` of `corpus-large/ssi-reference/ss_theory.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ssi_reference.ss_theory.helper_issuance_implies_registration.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Reference_SSI.deep _root_.Reference_SSI.helper_issuance_implies_registration.deep :=
  Reference_SSI.helper_issuance_implies_registration.proof
#semantics_holds_axioms TamarinProofs.Large.ssi_reference.ss_theory.helper_issuance_implies_registration.holds via Reference_SSI.helper_issuance_implies_registration.proof
