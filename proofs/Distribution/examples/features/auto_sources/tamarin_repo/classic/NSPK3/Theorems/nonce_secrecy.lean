import Distribution.examples.features.auto_sources.tamarin_repo.classic.NSPK3.Replay.nonce_secrecy
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NSPK3.nonce_secrecy` of `examples/features/auto-sources/tamarin-repo/classic/NSPK3.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.classic.NSPK3.nonce_secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSPK3.deep _root_.NSPK3.nonce_secrecy.deep :=
  NSPK3.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.classic.NSPK3.nonce_secrecy.fails via NSPK3.Replay.refutation
