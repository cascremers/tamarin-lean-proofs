import External.emverify_visa_dda.Visa_DDA_Low_Fix.Replay.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Visa_DDA_Low_Fix.executable` of `corpus-large/emverify-visa-dda/Visa_DDA_Low_Fix.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Large.emverify_visa_dda.Visa_DDA_Low_Fix.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Visa_DDA_Low_Fix.deep _root_.Visa_DDA_Low_Fix.executable.deep :=
  Visa_DDA_Low_Fix.Replay.proof
#semantics_holds_axioms TamarinProofs.Large.emverify_visa_dda.Visa_DDA_Low_Fix.executable.holds via Visa_DDA_Low_Fix.Replay.proof
