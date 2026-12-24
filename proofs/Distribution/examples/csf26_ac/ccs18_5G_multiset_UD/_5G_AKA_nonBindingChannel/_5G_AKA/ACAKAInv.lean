/-
  Design document §14 item 38 (D204, D205): `Distribution/examples/ccs18_5G/_5G_AKA_nonBindingChannel/proofs/Shared/AKAPrintedInv.lean` ported to
  `examples/csf26-ac/ccs18-5G-multiset-UD/5G-AKA-nonBindingChannel/5G_AKA.spthy`, the copy of 5G AKA whose
  multiset union is the user-defined AC symbol `add` (`scripts/port_ac_multiset.py`; the label theory for
  user multisets, `TamarinDyLean/ProtocolProofs/ACLabels.lean`, and the `_ac` proof setup, `TamarinDyLean/ProtocolProofs/ACProofSetup.lean`,
  in place of `KnownEqs`). The original's description follows.
-/
/-
  Design document §16: the invariant of the 5G AKA secrecy and agreement lemmas holds on every trace:
  each rule keeps it (`AKAPrintedRulesG1` … `G4`; the setup is `AKAPrintedInvSetup`).
-/
import TamarinDyLean.ProtocolProofs.ACProofSetup
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKARulesG1
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKARulesG2
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKARulesG3
import Distribution.examples.csf26_ac.ccs18_5G_multiset_UD._5G_AKA_nonBindingChannel._5G_AKA.ACAKARulesG4

open DY Tamarin

namespace «5G_aka»

/-- Every rule keeps the invariant. -/
theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, send_secure_ok⟩
  · exact ⟨_, receive_secure_ok⟩
  · exact ⟨_, secureChannel_compromised_in_ok⟩
  · exact ⟨_, secureChannel_compromised_out_ok⟩
  · exact ⟨_, init_servNet_ok⟩
  · exact ⟨_, init_homeNet_ok⟩
  · exact ⟨_, add_subscription_ok⟩
  · exact ⟨_, reveal_Ltk_Sym_ok⟩
  · exact ⟨_, reveal_Ltk_Sqn_ok⟩
  · exact ⟨_, reveal_Ltk_supi_ok⟩
  · exact ⟨_, reveal_sk_HN_ok⟩
  · exact ⟨_, ue_sqn_increase_ok⟩
  · exact ⟨_, ue_send_attachReq_ok⟩
  · exact ⟨_, seaf_receive_attachReq_send_air_ok⟩
  · exact ⟨_, hss_receive_air_send_aia_ok⟩
  · exact ⟨_, seaf_receive_aia_send_authReq_ok⟩
  · exact ⟨_, ue_receive_authReq_freshness_success_send_authResp_ok⟩
  · exact ⟨_, ue_receive_authReq_fail_freshness_send_sync_failure_ok⟩
  · exact ⟨_, seaf_receive_authResp_send_ac_ok⟩
  · exact ⟨_, seaf_receive_syncFailure_send_authSync_ok⟩
  · exact ⟨_, hss_receive_ac_send_aca_ok⟩
  · exact ⟨_, seaf_receive_aca_ok⟩
  · exact ⟨_, hss_receive_authSync_ok⟩
  · exact ⟨_, ue_key_confirmation_ok⟩
  · exact ⟨_, seaf_key_confirmation_check_ok⟩

end «5G_aka»
