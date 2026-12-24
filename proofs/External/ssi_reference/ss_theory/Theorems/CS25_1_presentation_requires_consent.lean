import External.ssi_reference.ss_theory.CS25_1_presentation_requires_consent
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Reference_SSI.CS25_1_presentation_requires_consent` of `corpus-large/ssi-reference/ss_theory.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ssi_reference.ss_theory.CS25_1_presentation_requires_consent.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Reference_SSI.deep _root_.Reference_SSI.CS25_1_presentation_requires_consent.deep :=
  Reference_SSI.CS25_1_presentation_requires_consent.proof
#semantics_holds_axioms TamarinProofs.Large.ssi_reference.ss_theory.CS25_1_presentation_requires_consent.holds via Reference_SSI.CS25_1_presentation_requires_consent.proof
