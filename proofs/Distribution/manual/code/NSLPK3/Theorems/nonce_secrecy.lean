import Distribution.manual.code.NSLPK3.Proofs
import Distribution.manual.code.NSLPK3.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NSLPK3.nonce_secrecy` of `manual/code/NSLPK3.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.manual.code.NSLPK3.nonce_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSLPK3.deep _root_.NSLPK3.nonce_secrecy.deep :=
  NSLPK3.nonce_secrecy.semantics_iff.2 NSLPK3.nonce_secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.manual.code.NSLPK3.nonce_secrecy.holds via NSLPK3.nonce_secrecy_proof
