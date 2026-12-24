import Distribution.examples.features.auto_sources.tamarin_repo.loops.JCS12_Typing_Example_without_SL.BeyondJCS12NoSLProofs
import Distribution.examples.features.auto_sources.tamarin_repo.loops.JCS12_Typing_Example_without_SL.Correspondence.BeyondJCS12NoSL
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `JCS12_Typing_Example.Client_auth` of `examples/features/auto-sources/tamarin-repo/loops/JCS12_Typing_Example-without-SL.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.loops.JCS12_Typing_Example_without_SL.Client_auth.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.JCS12_Typing_Example.deep _root_.JCS12_Typing_Example.Client_auth.deep :=
  JCS12_Typing_Example.Client_auth.semantics_iff.2 JCS12_Typing_Example.Client_auth_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.features.auto_sources.tamarin_repo.loops.JCS12_Typing_Example_without_SL.Client_auth.holds via JCS12_Typing_Example.Client_auth_proof
