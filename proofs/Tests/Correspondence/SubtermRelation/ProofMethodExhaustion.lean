/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for `examples/regression/trace/proof-method-exhaustion.spthy`,
  whose lemma `sibling` is `Ex x y #i. Seen(x,y)@i & x << y`.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory in the fragment, `L.semantics_iff`. One module has one use of the command, since the
  command creates the DyLean instances of the theory's model.
-/
import Distribution.examples.regression.trace.proof_method_exhaustion.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace ProofMethodExhaustion
#tamarin_semantics_iff
end ProofMethodExhaustion

/-- The lemma with `<<` holds in the semantics of the Tamarin book iff the generated statement
    holds in Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) ProofMethodExhaustion.deep
    ProofMethodExhaustion.sibling.deep ↔ ProofMethodExhaustion.sibling :=
  ProofMethodExhaustion.sibling.semantics_iff
