import Distribution.manual.code.example.Proofs
import Distribution.manual.code.example.Correspondence
import TamarinDyLean.SemanticsHolds

/-! The theorems of `Distribution.manual.code.example.Proofs` as statements of Tamarin's trace semantics (D402). -/

/-- `ex1.Accept_Secret` of `examples/cav13/DH_example.spthy`, `manual/code/example.spthy` holds in Tamarin's trace semantics. -/
theorem ex1.Accept_Secret.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV ex1.deep ex1.Accept_Secret.deep :=
  ex1.Accept_Secret.semantics_iff.2 ex1.Accept_Secret_proof
#semantics_holds_axioms ex1.Accept_Secret.holds via ex1.Accept_Secret_proof
