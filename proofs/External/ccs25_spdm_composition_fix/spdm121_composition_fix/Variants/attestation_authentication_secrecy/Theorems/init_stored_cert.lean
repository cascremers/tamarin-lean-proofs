import External.ccs25_spdm_composition_fix.spdm121_composition_fix.Variants.attestation_authentication_secrecy.StoredDigest
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `composition_spdm_fix.init_stored_cert` of `corpus-large/ccs25-spdm-composition-fix/spdm121_composition_fix+attestation+authentication+secrecy.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.ccs25_spdm_composition_fix.spdm121_composition_fix_attestation_authentication_secrecy.init_stored_cert.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.composition_spdm_fix.deep _root_.composition_spdm_fix.init_stored_cert.deep :=
  composition_spdm_fix.Stored.init_stored_cert.proof
#semantics_holds_axioms TamarinProofs.Large.ccs25_spdm_composition_fix.spdm121_composition_fix_attestation_authentication_secrecy.init_stored_cert.holds via composition_spdm_fix.Stored.init_stored_cert.proof
