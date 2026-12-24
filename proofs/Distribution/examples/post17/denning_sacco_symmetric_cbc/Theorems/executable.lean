import Distribution.examples.post17.denning_sacco_symmetric_cbc.Replay.executable
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `dsscbc.executable` of `examples/post17/denning_sacco_symmetric_cbc.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.post17.denning_sacco_symmetric_cbc.executable.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.dsscbc.deep _root_.dsscbc.executable.deep :=
  dsscbc.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.post17.denning_sacco_symmetric_cbc.executable.holds via dsscbc.Replay.proof
