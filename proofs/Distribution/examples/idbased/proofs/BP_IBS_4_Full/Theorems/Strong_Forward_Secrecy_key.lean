import Distribution.examples.idbased.proofs.BP_IBS_4_Full.IdBasedPrintedIBS4StrongForwardSecrecyProofs
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `BP_IBS_4.Strong_Forward_Secrecy_key` of `examples/idbased/proofs/BP_IBS_4_Full.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_4_Full.Strong_Forward_Secrecy_key.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.BP_IBS_4.deep _root_.BP_IBS_4.Strong_Forward_Secrecy_key.deep :=
  BP_IBS_4.Strong_Forward_Secrecy_key_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.idbased.proofs.BP_IBS_4_Full.Strong_Forward_Secrecy_key.holds via BP_IBS_4.Strong_Forward_Secrecy_key_proof
