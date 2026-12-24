import Distribution.examples.experiments.DJB.DjbResponderAttackProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DJB.KI_Perfect_Forward_Secrecy_R` of `examples/experiments/DJB.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.experiments.DJB.KI_Perfect_Forward_Secrecy_R.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DJB.deep _root_.DJB.KI_Perfect_Forward_Secrecy_R.deep :=
  DJB.Replay.KI_Perfect_Forward_Secrecy_R_refutation
#semantics_holds_axioms TamarinProofs.Distribution.examples.experiments.DJB.KI_Perfect_Forward_Secrecy_R.fails via DJB.Replay.KI_Perfect_Forward_Secrecy_R_refutation
