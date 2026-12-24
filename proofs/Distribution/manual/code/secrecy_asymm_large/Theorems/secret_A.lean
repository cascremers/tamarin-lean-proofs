import Distribution.manual.code.secrecy_asymm_large.Proofs
import Distribution.manual.code.secrecy_asymm_large.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `secrecy_template.secret_A` of `manual/code/secrecy-asymm-large.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.secrecy_asymm_large.secret_A.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.secrecy_template.deep _root_.secrecy_template.secret_A.deep :=
  secrecy_template.secret_A.semantics_iff.2 secrecy_template.secret_A_proof
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.secrecy_asymm_large.secret_A.holds via secrecy_template.secret_A_proof
