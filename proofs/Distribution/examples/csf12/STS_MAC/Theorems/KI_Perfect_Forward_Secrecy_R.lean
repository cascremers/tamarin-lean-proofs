import Distribution.examples.csf12.STS_MAC.Replay.KI_Perfect_Forward_Secrecy_R
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `STS_MAC.KI_Perfect_Forward_Secrecy_R` of `examples/csf12/STS_MAC.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf12.STS_MAC.KI_Perfect_Forward_Secrecy_R.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.STS_MAC.deep _root_.STS_MAC.KI_Perfect_Forward_Secrecy_R.deep :=
  STS_MAC.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf12.STS_MAC.KI_Perfect_Forward_Secrecy_R.fails via STS_MAC.Replay.refutation
