import Distribution.examples.csf18_xor.LAK06.Replay.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LAK06.executable` of `examples/csf18-xor/LAK06.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf18_xor.LAK06.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LAK06.deep _root_.LAK06.executable.deep :=
  LAK06.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf18_xor.LAK06.executable.holds via LAK06.Replay.proof
