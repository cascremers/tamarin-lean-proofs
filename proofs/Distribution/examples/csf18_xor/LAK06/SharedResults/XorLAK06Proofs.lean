import Distribution.examples.csf18_xor.LAK06.XorLAK06Proofs
import Distribution.examples.csf18_xor.LAK06.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.examples.csf18_xor.LAK06.XorLAK06Proofs` as statements of Tamarin's trace semantics (D402). -/

/-- `LAK06.helpingSecrecy` of `examples/csf18-xor/LAK06.spthy`, `examples/features/xor/LAK06.spthy`, `examples/jcs19-xor/LAK06.spthy` holds in Tamarin's trace semantics. -/
theorem LAK06.helpingSecrecy.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV LAK06.deep LAK06.helpingSecrecy.deep :=
  LAK06.helpingSecrecy.semantics_iff.2 LAK06.helpingSecrecy_proof
#semantics_holds_axioms LAK06.helpingSecrecy.holds via LAK06.helpingSecrecy_proof
