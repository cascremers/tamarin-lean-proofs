import TamarinDyLean.Correspondence.RuleSubset
import Generated.Correspondence.Distribution.examples.jcs18.dnp3_proven.Theory
import Generated.SemanticResults.Distribution.examples.jcs18.trace_existence.Dnp3TraceExistsDYProofs

namespace DNP3AsymmProven

/-- The printed protocol omits the authority-private-key reveal rule of the
trace-existence model. Every remaining rule appears in the same order. -/
private theorem rules_in_trace_model : deep.rules.Sublist DNP3AsymmTraceExists.deep.rules := by
  restrictions_sublist

theorem of_trace_model {L : Tamarin.Semantics.Lemma}
    (proof : Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV DNP3AsymmTraceExists.deep L)
    (universal : L.traceQuantifier = .allTraces) :
    Tamarin.Semantics.Holds Tamarin.Semantics.FV Tamarin.Semantics.PV deep L :=
  proof.of_rule_subset rfl rules_in_trace_model.subset
    (by change _ ⊆ _; exact List.Subset.refl _) universal

end DNP3AsymmProven
