import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessB.Theory
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessB.GjmResponderProgress

open DY Tamarin Tamarin.SapicR
open Tamarin.Notation

namespace GJMLocks
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

attribute [local simp] Init MessageID_rule Par Rep_01 Rep_11 in_c_A_B_TTP_TTP_TEXT_11 event_TTP_TTP_TTP_111 Par1111 Par11111 Par111111 new_sida1111111 event_StartA_A_B_A_B_TEXT_TTP_TTP_sida11111111 out_c_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP_111111111 in_c_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP_11111111111 out_c_sign_A_B_TEXT_TTP_TTP_1_sk_A111111111111 in_c_sign_A_B_TEXT_TTP_TTP_2_sk_B11111111111111 event_ContractA_A_B_A_B_TEXT_TTP_TTP_sida111111111111111 event_EndA4_A_B_A_B_TEXT_TTP_TTP_sida1111111111111111 Zero11111111111111111 out_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__11111111111112 in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_111111111111121 event_ContractA_A_B_A_B_TEXT_TTP_TTP_sida1111111111111211 event_EndA3_A_B_A_B_TEXT_TTP_TTP_sida11111111111112111 Zero111111111111121111 in_c_fakepcspk_B_sk_A_pk_TTP_TTP__A_B_TEXT_TTP_TTP_2_111111111121 out_c_sign_A_B_TEXT_TTP_TTP_1_sk_A1111111111211 in_c_sign_A_B_TEXT_TTP_TTP_2_sk_B111111111121111 event_ContractA_A_B_A_B_TEXT_TTP_TTP_sida1111111111211111 event_EndA4_A_B_A_B_TEXT_TTP_TTP_sida11111111112111111 Zero111111111121111111 out_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_fakepcspk_B_sk_A_pk_TTP_TTP__A_B_TEXT_TTP_TTP_2__111111111121112 in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_1111111111211121 event_ContractA_A_B_A_B_TEXT_TTP_TTP_sida11111111112111211 event_EndA3_A_B_A_B_TEXT_TTP_TTP_sida111111111121112111 Zero1111111111211121111 out_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__111111111122 in_r_A_sida_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__11111111112211 event_AbortA_A_B_A_B_TEXT_TTP_TTP_sida111111111122111 event_EndA1_A_B_A_B_TEXT_TTP_TTP_sida1111111111221111 Zero11111111112211111 in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_11111111112212 event_ContractA_A_B_A_B_TEXT_TTP_TTP_sida111111111122121 event_EndA2_A_B_A_B_TEXT_TTP_TTP_sida1111111111221211 Zero11111111112212111 in_c_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP_11111121 new_sidb111111211 event_StartB_A_B_A_B_TEXT_TTP_TTP_sidb1111112111 event_Bstarted_A_B_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP_11111121111 out_c_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP_111111211111 in_c_sign_A_B_TEXT_TTP_TTP_1_sk_A11111121111111 event_ContractB_A_B_A_B_TEXT_TTP_TTP_sidb111111211111111 event_EndB3_A_B_A_B_TEXT_TTP_TTP_sidb1111112111111111 out_c_sign_A_B_TEXT_TTP_TTP_2_sk_B11111121111111111 Zero111111211111111111 out_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__11111121111112 in_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__1111112111111211 event_AbortB_A_B_A_B_TEXT_TTP_TTP_sidb11111121111112111 event_EndB1_A_B_A_B_TEXT_TTP_TTP_sidb111111211111121111 Zero1111112111111211111 in_r_B_sidb_sign_A_B_TEXT_TTP_TTP_1_sk_A_1111112111111212 event_ContractB_A_B_A_B_TEXT_TTP_TTP_sidb11111121111112121 event_EndB2_A_B_A_B_TEXT_TTP_TTP_sidb111111211111121211 Zero1111112111111212111 in_c_fakepcspk_A_sk_B_pk_TTP_TTP__A_B_TEXT_TTP_TTP_1_11111122 new_sidb111111221 event_StartB_A_B_A_B_TEXT_TTP_TTP_sidb1111112211 event_Bstarted_A_B_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP_11111122111 out_c_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP_111111221111 in_c_sign_A_B_TEXT_TTP_TTP_1_sk_A11111122111111 event_ContractB_A_B_A_B_TEXT_TTP_TTP_sidb111111221111111 event_EndB3_A_B_A_B_TEXT_TTP_TTP_sidb1111112211111111 out_c_sign_A_B_TEXT_TTP_TTP_2_sk_B11111122111111111 Zero111111221111111111 out_r_TTP_TTP_sidb_aenc_fakepcspk_A_sk_B_pk_TTP_TTP__A_B_TEXT_TTP_TTP_1__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__11111122111112 in_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__1111112211111211 event_AbortB_A_B_A_B_TEXT_TTP_TTP_sidb11111122111112111 event_EndB1_A_B_A_B_TEXT_TTP_TTP_sidb111111221111121111 Zero1111112211111211111 in_r_B_sidb_sign_A_B_TEXT_TTP_TTP_1_sk_A_1111112211111212 event_ContractB_A_B_A_B_TEXT_TTP_TTP_sidb11111122111112121 event_EndB2_A_B_A_B_TEXT_TTP_TTP_sidb111111221111121211 Zero1111112211111212111 in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_1111121 lock_A_B_TEXT_TTP_TTP_11111211 out_r_A_sida_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_sk_TTP_TTP__111112111 event_AbortCert_A_B_A_B_TEXT_TTP_TTP_1111121111 in_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__11111211111 out_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_sk_TTP_TTP__111112111111 Zero1111121111111 in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__11111221 lock_A_B_TEXT_TTP_TTP_111112211 event_AtriesResolve_A_B_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP_1111122111 out_r_A_sida_convertpcssk_TTP_TTP__pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__11111221111 in_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__111112211111 out_r_B_sidb_sign_A_B_TEXT_TTP_TTP_1_sk_A_1111122111111 event_ResolveCert_A_B_A_B_TEXT_TTP_TTP_11111221111111 Zero111112211111111 in_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__11111222 lock_A_B_TEXT_TTP_TTP_111112221 out_r_B_sidb_convertpcssk_TTP_TTP__pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__1111122211 event_ResolveCert_A_B_A_B_TEXT_TTP_TTP_11111222111 in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_1111122211111 out_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_11111222111111 Zero111112221111111 in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__1111122211112 out_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_11111222111121 Zero111112221111211 Par11112 in_c_sign_A_B_TEXT_TTP_TTP_1_sk_A_sign_A_B_TEXT_TTP_TTP_2_sk_B_111121 event_ContractJudge_A_B_A_B_TEXT_TTP_TTP_1111211 Zero11112111 in_c_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_sk_TTP_TTP_111122 event_AbortJudge_A_B_A_B_TEXT_TTP_TTP_1111221 Zero11112211 Rep_02 Rep_12 in_c_corrupt_x_21 event_Corrupt_x211 out_c_sk_x2111 Rep_021111 Rep_121111 in_r_x_sid_m_211111 Zero2111111

#tamarin_origin_kit origin_State_11111111
  origin_State_111111111
  origin_State_1111111111
  origin_State_1111111111221
  origin_State_1111112111
  origin_State_1111112211

abbrev completedB (es : List (Entry Fact Action)) (a b text ttp sid : Bytes) : Prop :=
  ((∃ j, ActionAt (build es) j (LAction.user (Action.ContractB a b (ct a b text ttp) sid))) ∨
    (∃ j, ActionAt (build es) j (LAction.user (Action.AbortB a b (ct a b text ttp) sid)))) ∨
    ∃ j, ActionAt (build es) j (LAction.user (Action.Corrupt b))

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hl : LinearE es)
  (hr : Restrictions (build es))

include hes in
theorem honestSidDistinct {p q : List (Entry Fact Action)} {σ : event_StartB_A_B_A_B_TEXT_TTP_TTP_sidb1111112111.Vars} {τ : in_r_A_sida_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__11111111112211.Vars} {hs ks : List Nat}
    (hsB : StepAt rules es p event_StartB_A_B_A_B_TEXT_TTP_TTP_sidb1111112111 σ hs)
    (hEnd : StepAt rules es q in_r_A_sida_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__11111111112211 τ ks) : τ.sida ≠ σ.sidb := by
  intro eqsid
  obtain ⟨_, -, store⟩ := prem0_stored hsB rfl
  obtain ⟨pB, σB, hbs, hB, rfl, eB⟩ := origin_State_1111112111 hes store
  obtain ⟨_, -, store⟩ := prem0_stored hEnd rfl
  obtain ⟨p1, σ1, hs1, h1, rfl, e1⟩ := origin_State_1111111111221 hes store
  obtain ⟨_, -, -, store⟩ := premK h1 1 rfl
  obtain ⟨p2, σ2, hs2, h2, rfl, e2⟩ := origin_State_1111111111 hes store
  obtain ⟨_, -, store⟩ := prem0_stored h2 rfl
  obtain ⟨p3, σ3, hs3, h3, rfl, e3⟩ := origin_State_111111111 hes store
  obtain ⟨_, -, store⟩ := prem0_stored h3 rfl
  obtain ⟨p4, σ4, hs4, h4, rfl, e4⟩ := origin_State_11111111 hes store
  have key : new_sida1111111.sida (freshVec p4.length new_sida1111111.nFresh) =
      new_sidb111111211.sidb (freshVec pB.length new_sidb111111211.nFresh) := by
    simpa only [e4, e3, e2, e1, eB] using eqsid
  exact fresh_ne' rule_names_nodup h4 hB (by decide) (i := 0) (j := 0) (by decide) (by decide) key

include hes in
theorem simulatedSidDistinct {p q : List (Entry Fact Action)} {σ : event_StartB_A_B_A_B_TEXT_TTP_TTP_sidb1111112211.Vars} {τ : in_r_A_sida_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__11111111112211.Vars} {hs ks : List Nat}
    (hsB : StepAt rules es p event_StartB_A_B_A_B_TEXT_TTP_TTP_sidb1111112211 σ hs)
    (hEnd : StepAt rules es q in_r_A_sida_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__11111111112211 τ ks) : τ.sida ≠ σ.sidb := by
  intro eqsid
  obtain ⟨_, -, store⟩ := prem0_stored hsB rfl
  obtain ⟨pB, σB, hbs, hB, rfl, eB⟩ := origin_State_1111112211 hes store
  obtain ⟨_, -, store⟩ := prem0_stored hEnd rfl
  obtain ⟨p1, σ1, hs1, h1, rfl, e1⟩ := origin_State_1111111111221 hes store
  obtain ⟨_, -, -, store⟩ := premK h1 1 rfl
  obtain ⟨p2, σ2, hs2, h2, rfl, e2⟩ := origin_State_1111111111 hes store
  obtain ⟨_, -, store⟩ := prem0_stored h2 rfl
  obtain ⟨p3, σ3, hs3, h3, rfl, e3⟩ := origin_State_111111111 hes store
  obtain ⟨_, -, store⟩ := prem0_stored h3 rfl
  obtain ⟨p4, σ4, hs4, h4, rfl, e4⟩ := origin_State_11111111 hes store
  have key : new_sida1111111.sida (freshVec p4.length new_sida1111111.nFresh) =
      new_sidb111111221.sidb (freshVec pB.length new_sidb111111221.nFresh) := by
    simpa only [e4, e3, e2, e1, eB] using eqsid
  exact fresh_ne' rule_names_nodup h4 hB (by decide) (i := 0) (j := 0) (by decide) (by decide) key

include hes hl hr in
theorem deliverSignatureForB {i : Nat} {mid a b text ttp sid : Bytes}
    (sent : ActionAt (build es) i (LAction.user (Action.Send mid (signatureForB a b text ttp sid)))) :
    completedB es a b text ttp sid := by
  obtain ⟨-, -, -, -, -, -, simulated, genuine, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, delivery, -⟩ := hr
  obtain ⟨_, received, _⟩ := delivery _ _ _ sent
  obtain ⟨p, r, σ, hs, step, rfl, hm⟩ := step_of trace_disjoint hes received
  have wf := step.wf
  rule_cases mem_rules step.mem at hm
  all_goals simp at hm wf
  all_goals msg_simp at hm
  · have params : σ.A = a ∧ σ.B = b ∧ σ.TEXT = text ∧ σ.TTP = ttp ∧ σ.sidb = sid := by
      grind only
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := params
    exact .inl (.inl (honestContractBReceipt hes hl genuine step))
  · have params : σ.A = a ∧ σ.B = b ∧ σ.TEXT = text ∧ σ.TTP = ttp ∧ σ.sidb = sid := by
      grind only
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := params
    exact .inl (.inl (simulatedContractBReceipt hes hl simulated step))
  · have who : σ.x = b := by grind only
    exact .inr (who ▸ corrupt_back hes step)

include hes hl hr in
theorem deliverAbortForB {i : Nat} {mid a b text ttp sid : Bytes}
    (distinctSid : ∀ {q τ ks}, StepAt rules es q in_r_A_sida_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__11111111112211 τ ks → τ.sida ≠ sid)
    (sent : ActionAt (build es) i (LAction.user (Action.Send mid (abortForB a b text ttp sid)))) :
    completedB es a b text ttp sid := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, simulated, genuine, -, -, -, -, -, -, -, -, -, -, -, delivery, -⟩ := hr
  obtain ⟨_, received, _⟩ := delivery _ _ _ sent
  obtain ⟨p, r, σ, hs, step, rfl, hm⟩ := step_of trace_disjoint hes received
  have wf := step.wf
  rule_cases mem_rules step.mem at hm
  all_goals simp at hm wf
  all_goals msg_simp at hm
  · exact (distinctSid step (by grind only)).elim
  · have params : σ.A = a ∧ σ.B = b ∧ σ.TEXT = text ∧ σ.TTP = ttp ∧ σ.sidb = sid := by
      grind only
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := params
    exact .inl (.inr (honestAbortBReceipt hes hl genuine step))
  · have params : σ.A = a ∧ σ.B = b ∧ σ.TEXT = text ∧ σ.TTP = ttp ∧ σ.sidb = sid := by
      grind only
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := params
    exact .inl (.inr (simulatedAbortBReceipt hes hl simulated step))
  · have who : σ.x = b := by grind only
    exact .inr (who ▸ corrupt_back hes step)

include hes hl hr in
theorem deliverResolveB {i : Nat} {mid a b text ttp sid : Bytes}
    (distinctSid : ∀ {q τ ks}, StepAt rules es q in_r_A_sida_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__11111111112211 τ ks → τ.sida ≠ sid)
    (sent : ActionAt (build es) i (LAction.user (Action.Send mid (resolveB a b text ttp sid)))) :
    completedB es a b text ttp sid := by
  have allRestrictions := hr
  obtain ⟨-, -, whenNew, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, whenResolved, whenAborted, -, -, -, -, -, -, -, -, delivery, -⟩ := hr
  obtain ⟨_, received, _⟩ := delivery _ _ _ sent
  obtain ⟨p, r, σ, hs, step, rfl, hm⟩ := step_of trace_disjoint hes received
  have wf := step.wf
  rule_cases mem_rules step.mem at hm
  all_goals simp at hm wf
  all_goals msg_simp at hm
  · have params : σ.A = a ∧ σ.B = b ∧ σ.TEXT = text ∧ σ.TTP = ttp ∧ σ.sidb = sid := by
      grind only
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := params
    obtain ⟨_, _, answer⟩ := abortReply hes hl whenAborted step
    exact deliverAbortForB hes hl allRestrictions distinctSid answer
  · have params : σ.A = a ∧ σ.B = b ∧ σ.TEXT = text ∧ σ.TTP = ttp ∧ σ.sidb = sid := by
      grind only
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := params
    obtain ⟨_, _, answer⟩ := signatureReply hes hl whenResolved step
    exact deliverSignatureForB hes hl allRestrictions answer
  · have params : σ.A = a ∧ σ.B = b ∧ σ.TEXT = text ∧ σ.TTP = ttp ∧ σ.sidb = sid := by
      grind only
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := params
    obtain ⟨_, _, answer⟩ := convertedReply hes hl whenNew step
    exact deliverSignatureForB hes hl allRestrictions answer
  · obtain ⟨-, hx, -⟩ := hm
    exact (pubv_ne wf.1 hx.symm).elim

include hes hr in
theorem simulatedRequestImpossible {i : Nat} {mid a b text ttp sid : Bytes}
    (sent : ActionAt (build es) i (LAction.user (Action.Send mid (resolveFakeB a b text ttp sid)))) : False := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, delivery, -⟩ := hr
  obtain ⟨_, received, _⟩ := delivery _ _ _ sent
  obtain ⟨p, r, σ, hs, step, rfl, hm⟩ := step_of trace_disjoint hes received
  have wf := step.wf
  rule_cases mem_rules step.mem at hm
  all_goals simp at hm wf
  all_goals msg_simp at hm
  obtain ⟨-, hx, -⟩ := hm
  exact pubv_ne wf.1 hx.symm

/-- Each responder run either completes the direct exchange or uses the reliable channel to
obtain the trusted party's response. Its fresh session name identifies the intended recipient. -/
theorem timelinessB_proof : timelinessB := by
  intro tr reachable linear hr i a b t sid start
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint reachable
  have hl := (linear_build trace_disjoint es).1 linear
  have allRestrictions := hr
  obtain ⟨-, -, -, simulated, -, -, -, -, -, -, -, -, genuine, -⟩ := hr
  obtain ⟨p, r, σ, hs, step, rfl, hm⟩ := step_of trace_disjoint hes start
  rule_cases mem_rules step.mem at hm
  all_goals simp at hm
  all_goals obtain ⟨rfl, rfl, rfl, rfl⟩ := hm
  · rcases honestResponderProgress hes hl genuine step with direct | ⟨_, _, request⟩
    · exact .inl (.inl direct)
    · exact deliverResolveB hes hl allRestrictions (fun h => honestSidDistinct hes step h) request
  · rcases simulatedResponderProgress hes hl simulated step with direct | ⟨_, _, request⟩
    · exact .inl (.inl direct)
    · exact (simulatedRequestImpossible hes allRestrictions request).elim

end GJMLocks
