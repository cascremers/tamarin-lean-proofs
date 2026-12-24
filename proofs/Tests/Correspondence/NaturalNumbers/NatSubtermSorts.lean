/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for
  `examples/regression/trace/nat-subterm-sorts.spthy` (`builtins: natural-numbers, hashing`).
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory in the fragment, `L.semantics_iff`. One module has one use of the command, since the
  command creates the DyLean instances of the theory's model.
-/
import Distribution.examples.regression.trace.nat_subterm_sorts.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace NatSubtermSorts
#tamarin_semantics_iff
end NatSubtermSorts
