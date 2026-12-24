import Distribution.examples.features.auto_sources.tamarin_repo.classic.NSLPK3_without_SL.Replay.session_key_setup_possible
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `NSLPK3.session_key_setup_possible` of `examples/features/auto-sources/tamarin-repo/classic/NSLPK3-without-SL.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.classic.NSLPK3_without_SL.session_key_setup_possible.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.NSLPK3.deep _root_.NSLPK3.session_key_setup_possible.deep :=
  NSLPK3.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.classic.NSLPK3_without_SL.session_key_setup_possible.holds via NSLPK3.Replay.proof
