import Distribution.examples.sapic.fast.basic.destructors.Proofs
import Generated.Correspondence.Distribution.examples.sapic.fast.basic.destructors.Theory
import TamarinDyLean.SemanticsHolds

/-- `Destructors.main2` of `examples/sapic/fast/basic/destructors.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.destructors.main2.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.Destructors.deep _root_.Destructors.main2.deep :=
  Destructors.main2.semantics_iff.2 Destructors.main2_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.destructors.main2.holds via Destructors.main2_proof
