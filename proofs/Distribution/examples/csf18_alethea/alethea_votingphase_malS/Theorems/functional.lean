import Distribution.examples.csf18_alethea.alethea_votingphase_malS.Replay.functional
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `alethea_votingphase_malS.functional` of `examples/csf18-alethea/alethea_votingphase_malS.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf18_alethea.alethea_votingphase_malS.functional.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.alethea_votingphase_malS.deep _root_.alethea_votingphase_malS.functional.deep :=
  alethea_votingphase_malS.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf18_alethea.alethea_votingphase_malS.functional.holds via alethea_votingphase_malS.Replay.proof
