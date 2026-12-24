import Distribution.examples.csf12.SignedDH_PFS.Proofs
import Distribution.examples.csf12.SignedDH_PFS.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `SignedDH_PFS.Perfect_Forward_Secrecy` of `examples/csf12/SignedDH_PFS.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf12.SignedDH_PFS.Perfect_Forward_Secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.SignedDH_PFS.deep _root_.SignedDH_PFS.Perfect_Forward_Secrecy.deep :=
  SignedDH_PFS.Perfect_Forward_Secrecy.semantics_iff.2 SignedDH_PFS.Perfect_Forward_Secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf12.SignedDH_PFS.Perfect_Forward_Secrecy.holds via SignedDH_PFS.Perfect_Forward_Secrecy_proof
