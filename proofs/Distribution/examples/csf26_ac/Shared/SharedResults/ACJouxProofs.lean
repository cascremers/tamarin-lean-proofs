import Distribution.examples.csf26_ac.Shared.ACJouxProofs
import Distribution.examples.csf26_ac.Shared.Correspondence.ACJoux
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf26_ac.Shared.ACJouxProofs` as statements of Tamarin's trace semantics (D402). -/

/-- `Joux.Session_Key_Secrecy_PFS` of `examples/csf26-ac/fast/Joux.spthy`, `examples/csf26-ac/multiset-UD/bilinear/Joux.spthy` holds in Tamarin's trace semantics. -/
theorem Joux.Session_Key_Secrecy_PFS.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV Joux.deep Joux.Session_Key_Secrecy_PFS.deep :=
  Joux.Session_Key_Secrecy_PFS.semantics_iff.2 Joux.Session_Key_Secrecy_PFS_proof
#semantics_holds_axioms Joux.Session_Key_Secrecy_PFS.holds via Joux.Session_Key_Secrecy_PFS_proof
