import Distribution.examples.csf12.STS_MAC.Replay.KI_Perfect_Forward_Secrecy_I
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `STS_MAC.KI_Perfect_Forward_Secrecy_I` of `examples/csf12/STS_MAC.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf12.STS_MAC.KI_Perfect_Forward_Secrecy_I.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.STS_MAC.deep _root_.STS_MAC.KI_Perfect_Forward_Secrecy_I.deep :=
  STS_MAC.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf12.STS_MAC.KI_Perfect_Forward_Secrecy_I.fails via STS_MAC.Replay.refutation
