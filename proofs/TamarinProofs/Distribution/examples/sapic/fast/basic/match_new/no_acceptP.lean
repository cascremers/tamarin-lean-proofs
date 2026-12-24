import Distribution.examples.sapic.fast.basic.match_new.Proofs
import Generated.Correspondence.Distribution.examples.sapic.fast.basic.match_new.Theory
import TamarinDyLean.SemanticsHolds

/-- `Test.no_acceptP` of `examples/sapic/fast/basic/match_new.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.match_new.no_acceptP.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Test.deep _root_.Test.no_acceptP.deep :=
  Test.no_acceptP.semantics_iff.2 Test.no_acceptP_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.match_new.no_acceptP.holds via Test.no_acceptP_proof
