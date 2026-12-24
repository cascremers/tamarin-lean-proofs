/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for `examples/csf26-ac/multiset-UD/multiset/counter.spthy`: the counter with the user-defined AC
  symbol `add/2 [AC]` and the element destructor `unionUD`, in place of the built-in `multiset`; its
  lemmas have `add` in their formulas.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.csf26_ac.Shared.ACCounter
import TamarinDyLean.SemanticsIff

open Tamarin

namespace counter
#tamarin_semantics_iff
end counter

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) counter.deep
    counter.counters_linear_order.deep ↔ counter.counters_linear_order :=
  counter.counters_linear_order.semantics_iff
