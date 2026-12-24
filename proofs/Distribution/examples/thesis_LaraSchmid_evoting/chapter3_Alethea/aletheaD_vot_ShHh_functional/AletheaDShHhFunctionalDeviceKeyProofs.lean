import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_ShHh_functional.Theory
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_ShHh_functional.AletheaDShHhFunctionalEligibility

open DY Tamarin
open Tamarin.Notation
namespace aletheaD_vot_ShHh_functional.FunctionalEligibility

/-- Device setup labels its signing key secret, while a known key must have a corrupt label. -/
theorem secretSskD_proof : secretSskD := by
  intro tr h _ _ sskD i hi ⟨j, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨_, _, _, keyInv, keyLabel⟩ := act_inv hinv hi
  obtain ⟨knownInv, corrupt⟩ := known_corrupt hinv hj
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ knownInv),
    ← label_trP (Bytes.wellFormed_of_invariant _ _ keyInv), keyLabel] at corrupt
  exact Label.not_isCorrupt_secret _ corrupt

end aletheaD_vot_ShHh_functional.FunctionalEligibility
