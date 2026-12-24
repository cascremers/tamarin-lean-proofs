import Distribution.examples.features.auto_sources.tamarin_repo.classic.NSPK3_without_SL.Proofs
import Distribution.examples.features.auto_sources.tamarin_repo.classic.NSPK3_without_SL.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NSPK3.injective_agree` of `examples/features/auto-sources/tamarin-repo/classic/NSPK3-without-SL.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.classic.NSPK3_without_SL.injective_agree.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSPK3.deep _root_.NSPK3.injective_agree.deep :=
  fun h => NSPK3.injective_agree_refutation (NSPK3.injective_agree.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.classic.NSPK3_without_SL.injective_agree.fails via NSPK3.injective_agree_refutation
