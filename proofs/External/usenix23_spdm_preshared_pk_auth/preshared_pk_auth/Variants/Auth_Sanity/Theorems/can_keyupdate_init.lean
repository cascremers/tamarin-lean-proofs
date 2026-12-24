import External.usenix23_spdm_preshared_pk_auth.preshared_pk_auth.Variants.Auth_Sanity.can_keyupdate_init
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `spdm_pk_auth.can_keyupdate_init` of `corpus-large/usenix23-spdm-preshared-pk-auth/preshared_pk_auth+Auth+Sanity.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.usenix23_spdm_preshared_pk_auth.preshared_pk_auth_Auth_Sanity.can_keyupdate_init.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_pk_auth.deep _root_.spdm_pk_auth.can_keyupdate_init.deep :=
  spdm_pk_auth.can_keyupdate_init.proof
#semantics_holds_axioms TamarinProofs.Large.usenix23_spdm_preshared_pk_auth.preshared_pk_auth_Auth_Sanity.can_keyupdate_init.holds via spdm_pk_auth.can_keyupdate_init.proof
