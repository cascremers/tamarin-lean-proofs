import Distribution.examples.features.auto_sources.tamarin_repo.classic.NSPK3.Replay.injective_agree
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NSPK3.injective_agree` of `examples/features/auto-sources/tamarin-repo/classic/NSPK3.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.classic.NSPK3.injective_agree.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSPK3.deep _root_.NSPK3.injective_agree.deep :=
  NSPK3.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.classic.NSPK3.injective_agree.fails via NSPK3.Replay.refutation
