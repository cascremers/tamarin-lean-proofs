/-
  Design document §16 (D70): `vacuous` and the negation of the exists-trace lemma `impossible`
  (which Tamarin falsifies): the restriction `Impossible` is `⊥`, so no trace satisfies it; of
  `examples/regression/trace/soundness-safety-false.spthy`, without hypotheses.
-/
import Distribution.examples.regression.trace.soundness_safety_false.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace SoundnessSafetyFalse

theorem vacuous_proof : vacuous := fun _ _ _ hres => hres.1.elim

/-- The exists-trace lemma `impossible`, which Tamarin falsifies, for the same reason. -/
theorem impossible_proof : ¬ impossible := fun ⟨_, _, _, hres, _⟩ => hres.1.elim

end SoundnessSafetyFalse
