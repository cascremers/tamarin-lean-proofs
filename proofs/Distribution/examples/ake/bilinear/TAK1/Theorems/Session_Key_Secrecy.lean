import Distribution.examples.ake.bilinear.TAK1.Proofs
import Distribution.examples.ake.bilinear.TAK1.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `TAK1.Session_Key_Secrecy` of `examples/ake/bilinear/TAK1.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ake.bilinear.TAK1.Session_Key_Secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.TAK1.deep _root_.TAK1.Session_Key_Secrecy.deep :=
  TAK1.Session_Key_Secrecy.semantics_iff.2 TAK1.Session_Key_Secrecy_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.ake.bilinear.TAK1.Session_Key_Secrecy.holds via TAK1.Session_Key_Secrecy_proof
