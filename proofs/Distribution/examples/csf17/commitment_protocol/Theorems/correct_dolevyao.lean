import Distribution.examples.csf17.commitment_protocol.Csf17CommitmentDYProofs
import Distribution.examples.csf17.commitment_protocol.Correspondence.DyLeanTheory
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `commitment_example.correct_dolevyao` of `examples/csf17/commitment-protocol.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.csf17.commitment_protocol.correct_dolevyao.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.commitment_example.deep _root_.commitment_example.correct_dolevyao.deep :=
  commitment_example.correct_dolevyao.semantics_iff.2 commitment_example.correct_dolevyao_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.csf17.commitment_protocol.correct_dolevyao.holds via commitment_example.correct_dolevyao_proof
