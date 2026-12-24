import Distribution.examples.csf26_ac.Shared.ACJouxEphkRevReplayProofs
import Distribution.examples.csf26_ac.Shared.Correspondence.ACJouxEphkRev
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf26_ac.Shared.ACJouxEphkRevReplayProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `Joux_EphkRev.Session_Key_Secrecy_PFS` of `examples/csf26-ac/fast/Joux_EphkRev.spthy`, `examples/csf26-ac/multiset-UD/bilinear/Joux_EphkRev.spthy` does not hold in Tamarin's trace semantics. -/
theorem Joux_EphkRev.Session_Key_Secrecy_PFS.fails :
    ¬ Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV Joux_EphkRev.deep Joux_EphkRev.Session_Key_Secrecy_PFS.deep :=
  fun h => Joux_EphkRev.Session_Key_Secrecy_PFS_refuted (Joux_EphkRev.Session_Key_Secrecy_PFS.semantics_iff.1 h)
#semantics_holds_axioms Joux_EphkRev.Session_Key_Secrecy_PFS.fails via Joux_EphkRev.Session_Key_Secrecy_PFS_refuted
