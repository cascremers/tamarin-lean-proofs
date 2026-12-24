import Distribution.examples.regression.trace.export_restriction_disjunction.Proofs
import Generated.Correspondence.Distribution.examples.regression.trace.export_restriction_disjunction.Theory
import TamarinDyLean.SemanticsHolds

/-- `export_restriction_disjunction.no_link_chain` of `examples/regression/trace/export-restriction-disjunction.spthy` holds in Tamarin's trace semantics. -/
theorem TamarinProofs.Distribution.examples.regression.trace.export_restriction_disjunction.no_link_chain.holds :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV _root_.export_restriction_disjunction.deep _root_.export_restriction_disjunction.no_link_chain.deep :=
  export_restriction_disjunction.no_link_chain.semantics_iff.2 export_restriction_disjunction.no_link_chain_proof
#semantics_holds_axioms TamarinProofs.Distribution.examples.regression.trace.export_restriction_disjunction.no_link_chain.holds via export_restriction_disjunction.no_link_chain_proof
