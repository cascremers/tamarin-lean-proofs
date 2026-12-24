import Distribution.examples.csf12.STS_MAC_fix1.Proofs
import Generated.Correspondence.Distribution.examples.csf12.STS_MAC_fix1.Theory
import TamarinDyLean.SemanticsHolds

/-- `STS_MAC_fix1.KI_Perfect_Forward_Secrecy_I` of `examples/csf12/STS_MAC_fix1.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf12.STS_MAC_fix1.KI_Perfect_Forward_Secrecy_I.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.STS_MAC_fix1.deep _root_.STS_MAC_fix1.KI_Perfect_Forward_Secrecy_I.deep :=
  STS_MAC_fix1.KI_Perfect_Forward_Secrecy_I.semantics_iff.2 STS_MAC_fix1.KI_Perfect_Forward_Secrecy_I_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf12.STS_MAC_fix1.KI_Perfect_Forward_Secrecy_I.holds via STS_MAC_fix1.KI_Perfect_Forward_Secrecy_I_proof
