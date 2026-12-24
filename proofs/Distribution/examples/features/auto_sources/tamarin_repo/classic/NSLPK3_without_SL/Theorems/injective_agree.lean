import Distribution.examples.features.auto_sources.tamarin_repo.classic.NSLPK3_without_SL.Proofs
import Distribution.examples.features.auto_sources.tamarin_repo.classic.NSLPK3_without_SL.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NSLPK3.injective_agree` of `examples/features/auto-sources/tamarin-repo/classic/NSLPK3-without-SL.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.classic.NSLPK3_without_SL.injective_agree.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSLPK3.deep _root_.NSLPK3.injective_agree.deep :=
  NSLPK3.injective_agree.semantics_iff.2 NSLPK3.injective_agree_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.classic.NSLPK3_without_SL.injective_agree.holds via NSLPK3.injective_agree_proof
