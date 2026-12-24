/-
  Design document §16 (D70): the tautologies `negated_equivalence` and `expanded_equivalent` of `examples/regression/trace/negated-equivalence.spthy`, without hypotheses.
-/
import Distribution.examples.regression.trace.negated_equivalence.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace NegatedEquivalence

theorem negated_equivalence_proof : negated_equivalence := fun _ _ _ _ h => h.1 trivial

theorem expanded_equivalent_proof : expanded_equivalent := fun _ _ _ _ => .inl ⟨trivial, id⟩

end NegatedEquivalence
