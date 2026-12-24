/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for `examples/csf26-ac/multiset-UD/YubiSecure_KS_STM12/Yubikey_multiset.spthy`: `add/2 [AC]` with the
  element destructor `unionUD`.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.csf26_ac.Shared.ACYubikeyMultiset
import TamarinDyLean.SemanticsIff

open Tamarin

namespace YubikeyMultisets
#tamarin_semantics_iff
end YubikeyMultisets

/-- The lemma holds in the semantics of the Tamarin book iff the generated statement holds in
    Lean, without hypotheses. -/
example : Tamarin.Semantics.Holds (FreshValue := Tamarin.Semantics.FV) (PublicConstant := Tamarin.Semantics.PV) YubikeyMultisets.deep
    YubikeyMultisets.transitivity.deep ↔ YubikeyMultisets.transitivity :=
  YubikeyMultisets.transitivity.semantics_iff
