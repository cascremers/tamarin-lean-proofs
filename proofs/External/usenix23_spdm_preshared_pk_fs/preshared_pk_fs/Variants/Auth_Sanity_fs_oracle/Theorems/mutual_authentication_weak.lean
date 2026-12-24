import External.usenix23_spdm_preshared_pk_fs.preshared_pk_fs.Variants.Auth_Sanity_fs_oracle.mutual_authentication_weak
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `spdm_pk_fs.mutual_authentication_weak` of `corpus-large/usenix23-spdm-preshared-pk-fs/preshared_pk_fs+Auth+Sanity+fs+oracle.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.usenix23_spdm_preshared_pk_fs.preshared_pk_fs_Auth_Sanity_fs_oracle.mutual_authentication_weak.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.spdm_pk_fs.deep _root_.spdm_pk_fs.mutual_authentication_weak.deep :=
  spdm_pk_fs.mutual_authentication_weak.proof
#semantics_holds_axioms TamarinProofs.Large.usenix23_spdm_preshared_pk_fs.preshared_pk_fs_Auth_Sanity_fs_oracle.mutual_authentication_weak.holds via spdm_pk_fs.mutual_authentication_weak.proof
