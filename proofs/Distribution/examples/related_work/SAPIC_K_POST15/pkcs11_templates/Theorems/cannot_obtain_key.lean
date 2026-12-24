import Distribution.examples.related_work.SAPIC_K_POST15.pkcs11_templates.Proofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `PKCS11TemplatePolicy.cannot_obtain_key` of `examples/related_work/SAPIC_K_POST15/pkcs11-templates.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.related_work.SAPIC_K_POST15.pkcs11_templates.cannot_obtain_key.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.PKCS11TemplatePolicy.deep _root_.PKCS11TemplatePolicy.cannot_obtain_key.deep :=
  PKCS11TemplatePolicy.cannot_obtain_key_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.related_work.SAPIC_K_POST15.pkcs11_templates.cannot_obtain_key.holds via PKCS11TemplatePolicy.cannot_obtain_key_proof
