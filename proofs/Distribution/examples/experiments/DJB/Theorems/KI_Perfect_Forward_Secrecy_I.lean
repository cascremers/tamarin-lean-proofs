import Distribution.examples.experiments.DJB.DjbInitiatorSecrecyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `DJB.KI_Perfect_Forward_Secrecy_I` of `examples/experiments/DJB.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.experiments.DJB.KI_Perfect_Forward_Secrecy_I.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.DJB.deep _root_.DJB.KI_Perfect_Forward_Secrecy_I.deep :=
  DJB.KI_Perfect_Forward_Secrecy_I_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.experiments.DJB.KI_Perfect_Forward_Secrecy_I.holds via DJB.KI_Perfect_Forward_Secrecy_I_proof
