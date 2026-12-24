import Distribution.examples.sapic.fast.basic.ndc_nested.Proofs
import Generated.Correspondence.Distribution.examples.sapic.fast.basic.ndc_nested.Theory
import TamarinDyLean.SemanticsHolds

/-- `nestedNDC.A_excludesBC` of `examples/sapic/fast/basic/ndc-nested.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_nested.A_excludesBC.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.nestedNDC.deep _root_.nestedNDC.A_excludesBC.deep :=
  nestedNDC.A_excludesBC.semantics_iff.2 nestedNDC.A_excludesBC_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.sapic.fast.basic.ndc_nested.A_excludesBC.holds via nestedNDC.A_excludesBC_proof
