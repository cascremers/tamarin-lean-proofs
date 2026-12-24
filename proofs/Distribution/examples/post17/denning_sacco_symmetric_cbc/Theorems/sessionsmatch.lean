import Distribution.examples.post17.denning_sacco_symmetric_cbc.Replay.sessionsmatch
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `dsscbc.sessionsmatch` of `examples/post17/denning_sacco_symmetric_cbc.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.post17.denning_sacco_symmetric_cbc.sessionsmatch.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.dsscbc.deep _root_.dsscbc.sessionsmatch.deep :=
  dsscbc.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.post17.denning_sacco_symmetric_cbc.sessionsmatch.fails via dsscbc.Replay.refutation
