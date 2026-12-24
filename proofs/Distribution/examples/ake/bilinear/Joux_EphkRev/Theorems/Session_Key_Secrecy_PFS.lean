import Distribution.examples.ake.bilinear.Joux_EphkRev.Proofs
import Distribution.examples.ake.bilinear.Joux_EphkRev.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `Joux_EphkRev.Session_Key_Secrecy_PFS` of `examples/ake/bilinear/Joux_EphkRev.spthy` does not hold in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.ake.bilinear.Joux_EphkRev.Session_Key_Secrecy_PFS.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Joux_EphkRev.deep _root_.Joux_EphkRev.Session_Key_Secrecy_PFS.deep :=
  fun h => Joux_EphkRev.Session_Key_Secrecy_PFS_refuted (Joux_EphkRev.Session_Key_Secrecy_PFS.semantics_iff.1 h)
#semantics_holds_axioms TamarinProofs.Distribution.examples.ake.bilinear.Joux_EphkRev.Session_Key_Secrecy_PFS.fails via Joux_EphkRev.Session_Key_Secrecy_PFS_refuted
