import Distribution.examples.csf26_ac.multiset_UD.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.Theory
import Distribution.examples.csf26_ac.multiset_UD.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.AcYubiHsmAuthentication

open DY Tamarin

namespace Yubikey_and_YubiHSM_multiset
open Authentication

theorem otp_decode_does_not_help_adv_use_induction_proof : otp_decode_does_not_help_adv_use_induction := by
  intro tr h hlin hres t3 k2 k m sc enc mac ht3
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantU rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := ht3
  have hev := Trace.eventInv_of_eventLoggedAt ri t3 trP hinv hri _ hmem
  change ∃ j pid, _ at hev
  obtain ⟨j, pid, hj⟩ := hev
  rw [Trace.erase_prefix] at hj
  obtain ⟨hlt, hj'⟩ := actionAt_prefix hj
  exact ⟨j, pid, hj', hlt⟩

end Yubikey_and_YubiHSM_multiset
