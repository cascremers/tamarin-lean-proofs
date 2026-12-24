/- Proofs about `proof-method-exhaustion.spthy` read with `-D=INVALID`
(`examples/regression/trace/proof-method-exhaustion+INVALID.spthy`).

Tamarin's proofs of the lemmas below hold of this configuration only: the file's proofs do not
give them (design decision D415). Each is proved in the DyLean model that `#tamarin_dylean`
derives from the configuration's theory, with Bob DyLean's method: `<lemma>_model` follows a
trace back through the rule instances that logged its actions and concluded their premises, and
uses the restrictions; `<lemma>_proof` carries it to Tamarin's semantics with the model's
`semantics_iff`, which `#tamarin_model_correspondence` proves for this theory. -/
import Distribution.examples.regression.trace.proof_method_exhaustion.Variants.INVALID.Theory
import TamarinDyLean.DyLeanProof
import TamarinDyLean.Traces.Origin

#tamarin_dylean ProofMethodExhaustion_INVALID.deep as ProofMethodExhaustion_INVALID.DyLean

namespace ProofMethodExhaustion_INVALID.DyLean
#tamarin_model_correspondence
end ProofMethodExhaustion_INVALID.DyLean

namespace ProofMethodExhaustion_INVALID
open Tamarin Tamarin.Semantics TamarinDyLean DY

/-- **`simplifiable`** of the derived DyLean model. -/
theorem simplifiable_model : DyLean.Holds simplifiable.deep := by
  simp (config := {decide := true}) [DyLean.Holds, DSL.Holds, simplifiable.deep, AllTraces, Theory.formula,
      Formula.dsl,
    updEnv, Formula.nfVars, Term.nfVars, nfSym, Term.ev, Term.evs]

/-- **`simplifiable`**: the model's proof, carried over by `semantics_iff`. -/
theorem simplifiable_proof : simplifiable :=
  (DyLean.semantics_iff _ (by simp [DyLean.theoryData, deep]) (by decide +kernel)).2 simplifiable_model

end ProofMethodExhaustion_INVALID
