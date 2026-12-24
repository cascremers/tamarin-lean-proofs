/-
  Design document §16 (D70): `restriction_applies`, which the restriction `finish_after_start` states, of `examples/regression/trace/existential-restriction.spthy`, without hypotheses.
-/
import Distribution.examples.regression.trace.existential_restriction.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin

namespace ExistentialRestriction

theorem restriction_applies_proof : restriction_applies := fun _ _ _ hres => hres.1

end ExistentialRestriction
