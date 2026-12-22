/-
  Design document §14 item 38 (D204): the lemma `dummy` (`not(F)`) of
  `examples/csf26-ac/ccs18-5G-xor-UD/5G-AKA-bindingChannel/5G_AKA_fix.spthy`, the copy of 5G AKA whose exclusive or is a
  user-defined AC symbol, without hypotheses. (Its other lemmas need the label theory for user AC
  symbols, which `KnownEqs` excludes.)
-/
import TamarinTests5G.ACXorAKABindFix

open DY Tamarin

namespace «5G_aka_fix»

/-- **`dummy`**: `not(F)`. -/
theorem dummy_proof : dummy := by
  intro _ _ _ _ h; exact h

end «5G_aka_fix»
