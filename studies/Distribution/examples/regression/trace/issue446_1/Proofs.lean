/-
  Design document §16 (D70): the tautologies `lemma_verified` and `lemma_falsified` (both verified) of `examples/regression/trace/issue446-1.spthy`, without hypotheses.
-/
import Distribution.examples.regression.trace.issue446_1.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace lemma_falsified_verified

theorem lemma_verified_proof : lemma_verified := fun _ _ _ _ _ _ h => h

theorem lemma_falsified_proof : lemma_falsified := fun _ _ _ _ _ _ h => h

end lemma_falsified_verified
