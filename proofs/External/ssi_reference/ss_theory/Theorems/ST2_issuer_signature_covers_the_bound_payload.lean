import External.ssi_reference.ss_theory.ST2_issuer_signature_covers_the_bound_payload
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Reference_SSI.ST2_issuer_signature_covers_the_bound_payload` of `corpus-large/ssi-reference/ss_theory.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ssi_reference.ss_theory.ST2_issuer_signature_covers_the_bound_payload.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Reference_SSI.deep _root_.Reference_SSI.ST2_issuer_signature_covers_the_bound_payload.deep :=
  Reference_SSI.ST2_issuer_signature_covers_the_bound_payload.proof
#semantics_holds_axioms TamarinProofs.Large.ssi_reference.ss_theory.ST2_issuer_signature_covers_the_bound_payload.holds via Reference_SSI.ST2_issuer_signature_covers_the_bound_payload.proof
