/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for `examples/csf26-ac/jcs19-xor-UD/LAK06.spthy`: the user-defined AC symbol `xorr/2 [AC]` with the
  neutral element `zeroo` and the equations of an exclusive-or, in place of the built-in `xor`.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.csf26_ac.jcs19_xor_UD.LAK06.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace LAK06
#tamarin_semantics_iff
end LAK06

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) LAK06.deep
    LAK06.executable.deep ↔ LAK06.executable :=
  LAK06.executable.semantics_iff
