/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for
  `examples/regression/trace/issue216.spthy` (`equations [convergent]:`): threshold decryption,
  with the equation `comb(pdec(c, sk1), pdec(c, sk2)) = dec(c, plus(sk1, sk2))`, whose
  right-hand side can be rewritten again. The `theory` command puts derived rules in front of it
  (`Equations/Convergent.lean`). With them the equations pass the check `rulesStable`, and the
  command proves their confluence with the check that all critical pairs join
  (`Equation.joinableK`, `Equations/ConvergentCheck.lean`).
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory in the fragment, `L.semantics_iff`. One module has one use of the command, since the
  command creates the DyLean instances of the theory's model.
-/
import Distribution.examples.regression.trace.issue216.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace CTA
#tamarin_semantics_iff
end CTA

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) CTA.deep
    CTA.ClientAuth.deep ↔ CTA.ClientAuth :=
  CTA.ClientAuth.semantics_iff
