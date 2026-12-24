import Distribution.examples.csf26_ac.Shared.BpBaseACTAK1Proofs
import Distribution.examples.csf26_ac.Shared.Correspondence.BpBaseACTAK1
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf26_ac.Shared.BpBaseACTAK1Proofs` as statements of Tamarin's trace semantics (D402). -/

/-- `TAK1.Session_Key_Secrecy` of `examples/csf26-ac/fast/TAK1.spthy`, `examples/csf26-ac/multiset-UD/bilinear/TAK1.spthy` holds in Tamarin's trace semantics. -/
theorem TAK1.Session_Key_Secrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV TAK1.deep TAK1.Session_Key_Secrecy.deep :=
  TAK1.Session_Key_Secrecy.semantics_iff.2 TAK1.Session_Key_Secrecy_proof
#semantics_holds_axioms TAK1.Session_Key_Secrecy.holds via TAK1.Session_Key_Secrecy_proof
