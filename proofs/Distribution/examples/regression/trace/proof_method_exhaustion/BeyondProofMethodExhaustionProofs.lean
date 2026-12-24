/-
  Beyond Tamarin (improvement item 20, D269): `exhausted` and `saved_exhausted` of
  `examples/regression/trace/proof-method-exhaustion.spthy`, which Tamarin cannot decide: its
  search stops with "analysis cannot be finished" (`results/replay.tsv` status `incomplete`; the
  theory tests that an exhausted constraint system is not reported as a trace). Both are the
  all-traces formula `Ex x. x='a' & x='b'`, which no trace satisfies, so both are false (`¬ L`):
  the empty trace is reachable, linear and satisfies the theory's (empty) restrictions, and no
  value equals both `'a'` and `'b'`. Kernel-checked (`decide`), without hypotheses (D70). Listed
  in the historical `beyond.tsv` inventory; coverage counts the lemmas that Tamarin decides (D80).
-/
import Distribution.examples.regression.trace.proof_method_exhaustion.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace ProofMethodExhaustion

/-- No value is both `'a'` and `'b'`. -/
theorem no_witness : ¬ ∃ x : Bytes, x = pub "a" ∧ x = pub "b" := by
  rintro ⟨x, rfl, h⟩
  exact absurd (pub_eq_pub.1 h) (by decide)

/-- **`exhausted`** is false: the empty trace has no such `x`. -/
theorem exhausted_proof : ¬ exhausted := fun h =>
  no_witness (h Trace.empty .base (linear_of_nodup _ (by decide)) (Restrictions.of_eval _ rfl))

/-- **`saved_exhausted`** is false, as `exhausted`. -/
theorem saved_exhausted_proof : ¬ saved_exhausted := fun h =>
  no_witness (h Trace.empty .base (linear_of_nodup _ (by decide)) (Restrictions.of_eval _ rfl))

end ProofMethodExhaustion
