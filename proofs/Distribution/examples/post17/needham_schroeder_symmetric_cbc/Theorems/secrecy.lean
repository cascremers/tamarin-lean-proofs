import Distribution.examples.post17.needham_schroeder_symmetric_cbc.Replay.secrecy
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `nsscbc.secrecy` of `examples/post17/needham_schroeder_symmetric_cbc.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.post17.needham_schroeder_symmetric_cbc.secrecy.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.nsscbc.deep _root_.nsscbc.secrecy.deep :=
  nsscbc.Replay.refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.post17.needham_schroeder_symmetric_cbc.secrecy.fails via nsscbc.Replay.refutation
