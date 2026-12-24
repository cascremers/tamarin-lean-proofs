import Distribution.examples.ake.bilinear.Joux.Proofs
import Distribution.examples.ake.bilinear.Joux.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Joux.Session_Key_Secrecy_PFS` of `examples/ake/bilinear/Joux.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ake.bilinear.Joux.Session_Key_Secrecy_PFS.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Joux.deep _root_.Joux.Session_Key_Secrecy_PFS.deep :=
  Joux.Session_Key_Secrecy_PFS.semantics_iff.2 Joux.Session_Key_Secrecy_PFS_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.ake.bilinear.Joux.Session_Key_Secrecy_PFS.holds via Joux.Session_Key_Secrecy_PFS_proof
