import Distribution.examples.csf12.STS_MAC_fix2.Proofs
import Distribution.examples.csf12.STS_MAC_fix2.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `STS_MAC_fix2.KI_Perfect_Forward_Secrecy_R` of `examples/csf12/STS_MAC_fix2.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf12.STS_MAC_fix2.KI_Perfect_Forward_Secrecy_R.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.STS_MAC_fix2.deep _root_.STS_MAC_fix2.KI_Perfect_Forward_Secrecy_R.deep :=
  STS_MAC_fix2.KI_Perfect_Forward_Secrecy_R.semantics_iff.2 STS_MAC_fix2.KI_Perfect_Forward_Secrecy_R_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf12.STS_MAC_fix2.KI_Perfect_Forward_Secrecy_R.holds via STS_MAC_fix2.KI_Perfect_Forward_Secrecy_R_proof
