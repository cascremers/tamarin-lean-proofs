/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for `Tests/Regression/VerdictComparisons/TraceProperties/ContraSubAC.spthy`:
  `<<` with the user-defined AC symbol `madd/2 [AC]`, which has no neutral element. The book's
  relation and the DSL's both have `madd($x, $y) << madd($x, madd($y, $z))`.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory in the fragment, `L.semantics_iff`. One module has one use of the command, since the
  command creates the DyLean instances of the theory's model.
-/
import Regression.VerdictComparisons.TraceProperties.ContraSubAC
import TamarinDyLean.SemanticsIff

open Tamarin

namespace ContraSubAC
#tamarin_semantics_iff
end ContraSubAC

/-- The lemma `All a b #i. A(a, b) @ #i ==> not (a << b)` holds in the semantics of the Tamarin
    book iff the generated statement holds in Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) ContraSubAC.deep
    ContraSubAC.no_sub.deep ↔ ContraSubAC.no_sub :=
  ContraSubAC.no_sub.semantics_iff
