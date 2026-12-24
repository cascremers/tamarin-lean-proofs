/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for
  `examples/post17/chaum_unforgeability.spthy` (`equations [convergent]:`): Chaum's on-line e-cash protocol with blind signatures: a coin is spent at most once.
  The equation `unblind(sign(blind(m, r), k), r) = sign(m, k)` is not subterm-convergent. The
  theory is in the fragment because its equations pass the check `rulesStable`
  (`Equations/ConvergentCheck.lean`): rewriting at the root gives normal forms.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.post17.chaum_unforgeability.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace Chaum_Unforgeability
#tamarin_semantics_iff
end Chaum_Unforgeability

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) Chaum_Unforgeability.deep
    Chaum_Unforgeability.unforgeability.deep ↔ Chaum_Unforgeability.unforgeability :=
  Chaum_Unforgeability.unforgeability.semantics_iff
