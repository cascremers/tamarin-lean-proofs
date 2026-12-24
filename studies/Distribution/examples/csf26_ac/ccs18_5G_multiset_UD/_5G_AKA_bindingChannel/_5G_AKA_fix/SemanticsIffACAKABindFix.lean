/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for a 5G AKA theory of `examples/csf26-ac` with the built-in `xor` and the user-defined AC symbol
  `add/2 [AC]` with an element destructor: a built-in sum symbol and a user-defined one together.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_bindingChannel._5G_AKA_fix.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace «5G_aka_fix»
#tamarin_semantics_iff
end «5G_aka_fix»

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) «5G_aka_fix».deep
    «5G_aka_fix».dummy.deep ↔ «5G_aka_fix».dummy :=
  «5G_aka_fix».dummy.semantics_iff
