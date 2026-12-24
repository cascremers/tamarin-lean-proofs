import Distribution.manual.code.secrecy_asymm.Proofs
import Distribution.manual.code.secrecy_asymm.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `secrecy_asym_enc.secret_A` of `manual/code/secrecy-asymm.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.secrecy_asymm.secret_A.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.secrecy_asym_enc.deep _root_.secrecy_asym_enc.secret_A.deep :=
  secrecy_asym_enc.secret_A.semantics_iff.2 secrecy_asym_enc.secret_A_proof
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.secrecy_asymm.secret_A.holds via secrecy_asym_enc.secret_A_proof
