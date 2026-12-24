/-
  Beyond Tamarin (improvement item 20, D267): `CSQ_Uniqueness` of `examples/jcs18/trace-existence.spthy`, on which Tamarin times out
  within the corpus's limits (`results/replay.tsv` status `tamarin-timeout`; the theory notes that it
  "takes a while to do automatically, but can be solved by picking the proof methods with
  counter-related names"). `Dnp3TraceExistsUniqueProofs` already proves it as the helper `csq_unique`
  for `asdu_injective_agreement`: a step that logs `CSQ(id, v)` consumes the linear counter value
  `L_CounterValue(id, v)`, which one `CountUp` step stores (stored counters of one `id` are unique), so
  two such steps are one. Without hypotheses (D70); listed in the historical `beyond.tsv` inventory.
-/
import Distribution.examples.jcs18.trace_existence.Theory
import Distribution.examples.jcs18.trace_existence.Dnp3TraceExistsUniqueProofs

open DY Tamarin
open Tamarin.Notation

namespace DNP3AsymmTraceExists

/-- **`CSQ_Uniqueness`** (beyond Tamarin, D267): `csq_unique` above, for the lemma itself. -/
theorem CSQ_Uniqueness_proof : CSQ_Uniqueness := by
  rintro tr h hlin - id csq i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  exact csq_unique hes ((linear_build trace_disjoint es).1 hlin) hi hj

end DNP3AsymmTraceExists
