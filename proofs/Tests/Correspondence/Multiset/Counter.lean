/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for `examples/features/multiset/counter.spthy` (`builtins: multiset, symmetric-encryption, hashing`): a
  counter `x + '1'` in a linear fact, and lemmas with `+` in their formulas (`Ex z. x + z = y`).
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.features.multiset.counter.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace counter
#tamarin_semantics_iff
end counter

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) counter.deep
    counter.counter_increases.deep ↔ counter.counter_increases :=
  counter.counter_increases.semantics_iff
