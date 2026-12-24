import Distribution.examples.features.auto_sources.tamarin_repo.classic.NSPK3_without_SL.Proofs
import Distribution.examples.features.auto_sources.tamarin_repo.classic.NSPK3_without_SL.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NSPK3.nonce_secrecy` of `examples/features/auto-sources/tamarin-repo/classic/NSPK3-without-SL.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.classic.NSPK3_without_SL.nonce_secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSPK3.deep _root_.NSPK3.nonce_secrecy.deep :=
  fun h => NSPK3.nonce_secrecy_refutation (NSPK3.nonce_secrecy.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.classic.NSPK3_without_SL.nonce_secrecy.fails via NSPK3.nonce_secrecy_refutation
