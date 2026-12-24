import Distribution.examples.jcs19_xor.LD07.BeyondXorLD07Proofs
import Distribution.examples.jcs19_xor.LD07.Correspondence
import TamarinDyLean.SemanticsHolds

set_option autoImplicit false

/-- `LD07.helping_reader_start` of `examples/jcs19-xor/LD07.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.jcs19_xor.LD07.helping_reader_start.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.LD07.deep _root_.LD07.helping_reader_start.deep :=
  LD07.helping_reader_start.semantics_iff.2 LD07.helping_reader_start_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.jcs19_xor.LD07.helping_reader_start.holds via LD07.helping_reader_start_proof
