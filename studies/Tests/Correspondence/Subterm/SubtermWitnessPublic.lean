/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for `examples/regression/trace/subterm-witness-public.spthy`,
  whose lemmas and one restriction have atoms such as `"c" << x`, `a << x` and `h("c") << x`, with
  `builtins: hashing, dest-pairing`, a private function symbol and a destructor.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory in the fragment, `L.semantics_iff`. One module has one use of the command, since the
  command creates the DyLean instances of the theory's model.
-/
import Distribution.examples.regression.trace.subterm_witness_public.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace SubtermWitnessPublic
#tamarin_semantics_iff
end SubtermWitnessPublic

/-- The lemma `All x #i. Recv(x)@i ==> not ("c" << x)` holds in the semantics of the Tamarin book
    iff the generated statement holds in Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) SubtermWitnessPublic.deep
    SubtermWitnessPublic.public_constant_never.deep ↔ SubtermWitnessPublic.public_constant_never :=
  SubtermWitnessPublic.public_constant_never.semantics_iff
