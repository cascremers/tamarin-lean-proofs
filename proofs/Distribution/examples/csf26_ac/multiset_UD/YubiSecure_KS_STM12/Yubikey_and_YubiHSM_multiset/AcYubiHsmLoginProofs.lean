import Distribution.examples.csf26_ac.multiset_UD.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.Theory
import Distribution.examples.csf26_ac.multiset_UD.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.AcYubiHsmAuthentication

open DY Tamarin

namespace Yubikey_and_YubiHSM_multiset
open Authentication

theorem injective_correspondance_proof : injective_correspondance := by
  intro tr h hlin hres pid sid x otp t2 ht2
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := ht2
  have hev := Trace.eventInv_of_eventLoggedAt ri t2 trP hinv hri _ hmem
  change ∃ j, _ at hev
  obtain ⟨j, hj⟩ := hev
  rw [Trace.erase_prefix] at hj
  obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
  refine ⟨j, ⟨hj', hlt⟩, fun otp2 t3 ht3 => ?_⟩
  by_cases hne : t3 = t2
  · exact hne
  · exact (no_replay_proof trP.erase h hlin hres ⟨t3, t2, pid, sid, x, otp2, otp, ⟨ht3, ⟨ri, hri, hmem⟩⟩, hne⟩).elim

end Yubikey_and_YubiHSM_multiset
