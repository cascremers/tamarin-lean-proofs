/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for `examples/csf18-alethea/alethea_selectionphase_malS.spthy` (`builtins: signing,
  asymmetric-encryption, hashing, symmetric-encryption, multiset`).
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.csf18_alethea.alethea_selectionphase_malS.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace alethea_selectionphase_malS
#tamarin_semantics_iff
end alethea_selectionphase_malS

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) alethea_selectionphase_malS.deep
    alethea_selectionphase_malS.functional_env1.deep ↔ alethea_selectionphase_malS.functional_env1 :=
  alethea_selectionphase_malS.functional_env1.semantics_iff
