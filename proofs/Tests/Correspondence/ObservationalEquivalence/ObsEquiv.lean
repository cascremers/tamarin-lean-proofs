/-
  The book introduces bi-systems in “Observational Equivalence”, §“Observational equivalence in
  Tamarin”. This test uses the user manual’s example and checks the trace lemma `B_is_secret`
  on both sides with `#tamarin_semantics_iff`.
  The command, written once in the namespace of the bi-system, proves the hypotheses of
  `semantics_iff_dsl` for each side and, for each lemma `L` of a side, `L.semantics_iff`. It proves nothing
  about the equivalence statement of the bi-system, which has no meaning in the semantics.
-/
import Distribution.manual.code_ObsEquiv.ObservationalEquivalenceExample.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace ObservationalEquivalenceExample
#tamarin_semantics_iff
end ObservationalEquivalenceExample

/-- The lemma on the left side holds in the semantics of the Tamarin book, for the left instance
    of the bi-system, iff the generated statement holds in Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) ObservationalEquivalenceExample.left.deep
    ObservationalEquivalenceExample.left.B_is_secret.deep ↔ ObservationalEquivalenceExample.left.B_is_secret :=
  ObservationalEquivalenceExample.left.B_is_secret.semantics_iff

/-- The lemma on the right side holds in the semantics of the Tamarin book, for the right instance
    of the bi-system, iff the generated statement holds in Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) ObservationalEquivalenceExample.right.deep
    ObservationalEquivalenceExample.right.B_is_secret.deep ↔ ObservationalEquivalenceExample.right.B_is_secret :=
  ObservationalEquivalenceExample.right.B_is_secret.semantics_iff
