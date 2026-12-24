import Distribution.examples.csf18_alethea.alethea_selectionphase_malS.Replay.functional_env2
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `alethea_selectionphase_malS.functional_env2` of `examples/csf18-alethea/alethea_selectionphase_malS.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf18_alethea.alethea_selectionphase_malS.functional_env2.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.alethea_selectionphase_malS.deep _root_.alethea_selectionphase_malS.functional_env2.deep :=
  alethea_selectionphase_malS.Replay.proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf18_alethea.alethea_selectionphase_malS.functional_env2.holds via alethea_selectionphase_malS.Replay.proof
