/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for
  `examples/csf18-xor/chaum_offline_anonymity.spthy` (`equations [convergent]:`): Chaum's off-line e-cash protocol with blind signatures and the built-in `xor`.
  The equation `unblind(sign(blind(m, r), k), r) = sign(m, k)` is not subterm-convergent. The
  theory is in the fragment because its equations pass the check `rulesStable`
  (`Equations/ConvergentCheck.lean`): rewriting at the root gives normal forms.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.csf18_xor.chaum_offline_anonymity.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace Chaum_Offline_Anonymity
#tamarin_semantics_iff
end Chaum_Offline_Anonymity

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) Chaum_Offline_Anonymity.deep
    Chaum_Offline_Anonymity.exec.deep ↔ Chaum_Offline_Anonymity.exec :=
  Chaum_Offline_Anonymity.exec.semantics_iff
