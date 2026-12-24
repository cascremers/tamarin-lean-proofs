/-
  The theorem of `TamarinDyLean/Equations/Normalise.lean`, instantiated for a test theory.
-/
import Regression.LanguageExamples.ToySecrecyAuthentication

open DY Tamarin ToySecrecyAuthentication

namespace ToySecrecyAuthentication.Tests

/-- The theory's equations (pairing and symmetric encryption) are subterm-convergent. -/
theorem sig_subtermConvergent : sig.subtermConvergent = true := by native_decide

/-- Hence the theory's normaliser decides `=_E`. Confluence is checked by the converter's
    critical-pair test; the disjointness of DyLean's parts is assumed (see `AtomsDisjoint`). -/
theorem eval_decides (hd : AtomsDisjoint) (hc : Confluent Nat String sig.rules) (t u : GTerm) :
    t.eval sig = u.eval sig ↔ EqE sig.rules t u :=
  eval_eq_iff_eqE hd (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    sig_subtermConvergent hc t u

end ToySecrecyAuthentication.Tests
