/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for `examples/csf20-disputeResolution/PR1_ShHh.spthy` (`builtins: signing, multiset`, and
  equations of its own).
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.csf20_disputeResolution.PR1_ShHh.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace PR1_ShHh
#tamarin_semantics_iff
end PR1_ShHh

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) PR1_ShHh.deep
    PR1_ShHh.TimelyP.deep ↔ PR1_ShHh.TimelyP :=
  PR1_ShHh.TimelyP.semantics_iff
