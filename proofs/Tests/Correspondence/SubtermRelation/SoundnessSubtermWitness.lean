/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for `examples/regression/trace/soundness-subterm-witness.spthy`,
  whose lemmas have atoms `n << x`, `n << h(x)` and `"a" << x`, with `builtins: hashing`.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory in the fragment, `L.semantics_iff`. One module has one use of the command, since the
  command creates the DyLean instances of the theory's model.
-/
import Distribution.examples.regression.trace.soundness_subterm_witness.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace SoundnessSubtermWitness
#tamarin_semantics_iff
end SoundnessSubtermWitness

/-- The lemma `All n x #i #j. Secret(n)@i & Recv(x)@j ==> not (n << x)` holds in the semantics of
    the Tamarin book iff the generated statement holds in Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) SoundnessSubtermWitness.deep
    SoundnessSubtermWitness.hidden_subterm.deep ↔ SoundnessSubtermWitness.hidden_subterm :=
  SoundnessSubtermWitness.hidden_subterm.semantics_iff
