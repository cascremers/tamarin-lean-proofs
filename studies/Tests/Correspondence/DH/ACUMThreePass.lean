/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for
  `examples/csf26-ac/multiset-UD/dh/UM_three_pass_combined_fixed.spthy`
  (`builtins: diffie-hellman`, with the user-defined AC symbol `add/2 [AC]` and its element
  destructor `unionUD` in place of the built-in `multiset`, and an equation of its own).
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.csf26_ac.Shared.ACUmThreePassCombinedFixed
import TamarinDyLean.SemanticsIff

open Tamarin

namespace UM_three_pass_combined_fixed
#tamarin_semantics_iff
end UM_three_pass_combined_fixed

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV)
    UM_three_pass_combined_fixed.deep UM_three_pass_combined_fixed.CK_secure.deep ↔
      UM_three_pass_combined_fixed.CK_secure :=
  UM_three_pass_combined_fixed.CK_secure.semantics_iff
