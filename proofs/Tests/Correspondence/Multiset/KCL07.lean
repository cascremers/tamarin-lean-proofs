/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for `examples/features/xor/KCL07.spthy` (`builtins: xor, hashing`).
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.csf18_xor.KCL07.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace KCL07
#tamarin_semantics_iff
end KCL07

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) KCL07.deep
    KCL07.recentalive_tag.deep ↔ KCL07.recentalive_tag :=
  KCL07.recentalive_tag.semantics_iff
