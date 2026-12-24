import Distribution.examples.features.auto_sources.tamarin_repo.classic.NSLPK3_without_SL.Proofs
import Distribution.examples.features.auto_sources.tamarin_repo.classic.NSLPK3_without_SL.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NSLPK3.nonce_secrecy` of `examples/features/auto-sources/tamarin-repo/classic/NSLPK3-without-SL.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.classic.NSLPK3_without_SL.nonce_secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSLPK3.deep _root_.NSLPK3.nonce_secrecy.deep :=
  NSLPK3.nonce_secrecy.semantics_iff.2 NSLPK3.nonce_secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.classic.NSLPK3_without_SL.nonce_secrecy.holds via NSLPK3.nonce_secrecy_proof
