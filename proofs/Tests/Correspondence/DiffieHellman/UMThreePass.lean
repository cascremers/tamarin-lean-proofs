/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for
  `examples/ake/dh/UM_three_pass.spthy` (`builtins: diffie-hellman, hashing, multiset`, and an
  equation of its own): the Unified Model with key confirmation.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.ake.dh.UM_three_pass.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace UM_three_pass
#tamarin_semantics_iff
end UM_three_pass

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) UM_three_pass.deep
    UM_three_pass.CK_secure_UM3.deep ↔ UM_three_pass.CK_secure_UM3 :=
  UM_three_pass.CK_secure_UM3.semantics_iff
