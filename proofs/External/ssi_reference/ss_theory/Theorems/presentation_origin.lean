import External.ssi_reference.ss_theory.presentation_origin
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Reference_SSI.presentation_origin` of `corpus-large/ssi-reference/ss_theory.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ssi_reference.ss_theory.presentation_origin.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Reference_SSI.deep _root_.Reference_SSI.presentation_origin.deep :=
  Reference_SSI.presentation_origin.proof
#semantics_holds_axioms TamarinProofs.Large.ssi_reference.ss_theory.presentation_origin.holds via Reference_SSI.presentation_origin.proof
