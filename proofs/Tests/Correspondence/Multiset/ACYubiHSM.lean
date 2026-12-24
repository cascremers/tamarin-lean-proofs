/-
  `#tamarin_semantics_iff` (`TamarinDyLean/SemanticsIff.lean`) for `examples/csf26-ac/multiset-UD/YubiSecure_KS_STM12/Yubikey_and_YubiHSM_multiset.spthy`: the
  user-defined AC symbol `add/2 [AC]` with the element destructor `unionUD`, in place of the built-in
  `multiset`.
  The command proves the hypotheses of `semantics_iff_dsl` for the theory and, for each lemma `L` of
  the theory, `L.semantics_iff`. One module has one use of the command, since the command creates the
  DyLean instances of the theory's model.
-/
import Distribution.examples.csf26_ac.multiset_UD.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.Theory
import TamarinDyLean.SemanticsIff

open Tamarin

namespace Yubikey_and_YubiHSM_multiset
#tamarin_semantics_iff
end Yubikey_and_YubiHSM_multiset
