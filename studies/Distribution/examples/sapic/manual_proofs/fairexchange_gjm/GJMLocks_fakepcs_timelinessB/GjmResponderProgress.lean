import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessB.Theory
import Distribution.examples.sapic.manual_proofs.fairexchange_gjm.GJMLocks_fakepcs_timelinessB.SapicGjmTimelinessBProofs

open DY Tamarin Tamarin.SapicR
open Tamarin.Notation

namespace GJMLocks
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

attribute [local simp] Init MessageID_rule Par Rep_01 Rep_11 in_c_A_B_TTP_TTP_TEXT_11 event_TTP_TTP_TTP_111 Par1111 Par11111 Par111111 new_sida1111111 event_StartA_A_B_A_B_TEXT_TTP_TTP_sida11111111 out_c_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP_111111111 in_c_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP_11111111111 out_c_sign_A_B_TEXT_TTP_TTP_1_sk_A111111111111 in_c_sign_A_B_TEXT_TTP_TTP_2_sk_B11111111111111 event_ContractA_A_B_A_B_TEXT_TTP_TTP_sida111111111111111 event_EndA4_A_B_A_B_TEXT_TTP_TTP_sida1111111111111111 Zero11111111111111111 out_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__11111111111112 in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_111111111111121 event_ContractA_A_B_A_B_TEXT_TTP_TTP_sida1111111111111211 event_EndA3_A_B_A_B_TEXT_TTP_TTP_sida11111111111112111 Zero111111111111121111 in_c_fakepcspk_B_sk_A_pk_TTP_TTP__A_B_TEXT_TTP_TTP_2_111111111121 out_c_sign_A_B_TEXT_TTP_TTP_1_sk_A1111111111211 in_c_sign_A_B_TEXT_TTP_TTP_2_sk_B111111111121111 event_ContractA_A_B_A_B_TEXT_TTP_TTP_sida1111111111211111 event_EndA4_A_B_A_B_TEXT_TTP_TTP_sida11111111112111111 Zero111111111121111111 out_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_fakepcspk_B_sk_A_pk_TTP_TTP__A_B_TEXT_TTP_TTP_2__111111111121112 in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_1111111111211121 event_ContractA_A_B_A_B_TEXT_TTP_TTP_sida11111111112111211 event_EndA3_A_B_A_B_TEXT_TTP_TTP_sida111111111121112111 Zero1111111111211121111 out_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__111111111122 in_r_A_sida_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__11111111112211 event_AbortA_A_B_A_B_TEXT_TTP_TTP_sida111111111122111 event_EndA1_A_B_A_B_TEXT_TTP_TTP_sida1111111111221111 Zero11111111112211111 in_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_11111111112212 event_ContractA_A_B_A_B_TEXT_TTP_TTP_sida111111111122121 event_EndA2_A_B_A_B_TEXT_TTP_TTP_sida1111111111221211 Zero11111111112212111 in_c_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP_11111121 new_sidb111111211 event_StartB_A_B_A_B_TEXT_TTP_TTP_sidb1111112111 event_Bstarted_A_B_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP_11111121111 out_c_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP_111111211111 in_c_sign_A_B_TEXT_TTP_TTP_1_sk_A11111121111111 event_ContractB_A_B_A_B_TEXT_TTP_TTP_sidb111111211111111 event_EndB3_A_B_A_B_TEXT_TTP_TTP_sidb1111112111111111 out_c_sign_A_B_TEXT_TTP_TTP_2_sk_B11111121111111111 Zero111111211111111111 out_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__11111121111112 in_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__1111112111111211 event_AbortB_A_B_A_B_TEXT_TTP_TTP_sidb11111121111112111 event_EndB1_A_B_A_B_TEXT_TTP_TTP_sidb111111211111121111 Zero1111112111111211111 in_r_B_sidb_sign_A_B_TEXT_TTP_TTP_1_sk_A_1111112111111212 event_ContractB_A_B_A_B_TEXT_TTP_TTP_sidb11111121111112121 event_EndB2_A_B_A_B_TEXT_TTP_TTP_sidb111111211111121211 Zero1111112111111212111 in_c_fakepcspk_A_sk_B_pk_TTP_TTP__A_B_TEXT_TTP_TTP_1_11111122 new_sidb111111221 event_StartB_A_B_A_B_TEXT_TTP_TTP_sidb1111112211 event_Bstarted_A_B_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP_11111122111 out_c_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP_111111221111 in_c_sign_A_B_TEXT_TTP_TTP_1_sk_A11111122111111 event_ContractB_A_B_A_B_TEXT_TTP_TTP_sidb111111221111111 event_EndB3_A_B_A_B_TEXT_TTP_TTP_sidb1111112211111111 out_c_sign_A_B_TEXT_TTP_TTP_2_sk_B11111122111111111 Zero111111221111111111 out_r_TTP_TTP_sidb_aenc_fakepcspk_A_sk_B_pk_TTP_TTP__A_B_TEXT_TTP_TTP_1__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__11111122111112 in_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__1111112211111211 event_AbortB_A_B_A_B_TEXT_TTP_TTP_sidb11111122111112111 event_EndB1_A_B_A_B_TEXT_TTP_TTP_sidb111111221111121111 Zero1111112211111211111 in_r_B_sidb_sign_A_B_TEXT_TTP_TTP_1_sk_A_1111112211111212 event_ContractB_A_B_A_B_TEXT_TTP_TTP_sidb11111122111112121 event_EndB2_A_B_A_B_TEXT_TTP_TTP_sidb111111221111121211 Zero1111112211111212111 in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_1111121 lock_A_B_TEXT_TTP_TTP_11111211 out_r_A_sida_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_sk_TTP_TTP__111112111 event_AbortCert_A_B_A_B_TEXT_TTP_TTP_1111121111 in_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__11111211111 out_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_sk_TTP_TTP__111112111111 Zero1111121111111 in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__11111221 lock_A_B_TEXT_TTP_TTP_111112211 event_AtriesResolve_A_B_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP_1111122111 out_r_A_sida_convertpcssk_TTP_TTP__pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__11111221111 in_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__111112211111 out_r_B_sidb_sign_A_B_TEXT_TTP_TTP_1_sk_A_1111122111111 event_ResolveCert_A_B_A_B_TEXT_TTP_TTP_11111221111111 Zero111112211111111 in_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__11111222 lock_A_B_TEXT_TTP_TTP_111112221 out_r_B_sidb_convertpcssk_TTP_TTP__pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__1111122211 event_ResolveCert_A_B_A_B_TEXT_TTP_TTP_11111222111 in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_1111122211111 out_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_11111222111111 Zero111112221111111 in_r_TTP_TTP_sida_sign_A_B_TEXT_TTP_TTP_1_sk_A_pcssign_A_B_TEXT_TTP_TTP_2_sk_B_pk_A_pk_TTP_TTP__1111122211112 out_r_A_sida_sign_A_B_TEXT_TTP_TTP_2_sk_B_11111222111121 Zero111112221111211 Par11112 in_c_sign_A_B_TEXT_TTP_TTP_1_sk_A_sign_A_B_TEXT_TTP_TTP_2_sk_B_111121 event_ContractJudge_A_B_A_B_TEXT_TTP_TTP_1111211 Zero11112111 in_c_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A_sk_TTP_TTP_111122 event_AbortJudge_A_B_A_B_TEXT_TTP_TTP_1111221 Zero11112211 Rep_02 Rep_12 in_c_corrupt_x_21 event_Corrupt_x211 out_c_sk_x2111 Rep_021111 Rep_121111 in_r_x_sid_m_211111 Zero2111111

#tamarin_origin_kit event_StartB_A_B_A_B_TEXT_TTP_TTP_sidb1111112111.unique_prog_111111211
  event_StartB_A_B_A_B_TEXT_TTP_TTP_sidb1111112211.unique_prog_111111221
  in_r_B_sidb_sign_A_B_TEXT_TTP_TTP_1_sk_A_1111112111111212.unique_prog_11111121111112121
  in_r_B_sidb_sign_A_B_TEXT_TTP_TTP_1_sk_A_1111112211111212.unique_prog_11111122111112121
  in_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__1111112111111211.unique_prog_11111121111112111
  in_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__1111112211111211.unique_prog_11111122111112111
  in_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__11111211111.unique_prog_111112111111
  in_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__111112211111.unique_prog_1111122111111
  in_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__11111222.unique_prog_111112221
  origin_State_111111211
  origin_State_1111112111
  origin_State_11111121111
  origin_State_111111211111
  origin_State_1111112111111
  origin_State_111111211111111
  origin_State_1111112111111111
  origin_State_11111121111111111
  origin_State_11111121111112111
  origin_State_111111211111121111
  origin_State_11111121111112121
  origin_State_111111211111121211
  origin_State_111111221
  origin_State_1111112211
  origin_State_11111122111
  origin_State_111111221111
  origin_State_1111112211111
  origin_State_111111221111111
  origin_State_1111112211111111
  origin_State_11111122111111111
  origin_State_11111122111112111
  origin_State_111111221111121111
  origin_State_11111122111112121
  origin_State_111111221111121211
  origin_State_111112111111
  origin_State_1111122111111
  origin_State_11111221111111
  origin_State_111112221
  origin_State_1111122211
  origin_State_11111222111

/-- A request by B to resolve the contract, carrying A's private contract signature. -/
abbrev resolveB (a b text ttp sid : Bytes) : Bytes :=
  ⟪⟪pub "TTP", ttp⟫, sid, aenc_u(⟪pcs(sign_u(⟪ct a b text ttp, pub "1"⟫, sk(a)),
      pk(b), pk(⟪pub "TTP", ttp⟫)), sign_u(⟪ct a b text ttp, pub "2"⟫, sk(b))⟫,
      pk(⟪pub "TTP", ttp⟫))⟫

/-- B's other branch carries a simulated private contract signature. -/
abbrev resolveFakeB (a b text ttp sid : Bytes) : Bytes :=
  ⟪⟪pub "TTP", ttp⟫, sid, aenc_u(⟪fakepcs(pk(a), sk(b), pk(⟪pub "TTP", ttp⟫),
      ⟪ct a b text ttp, pub "1"⟫), sign_u(⟪ct a b text ttp, pub "2"⟫, sk(b))⟫,
      pk(⟪pub "TTP", ttp⟫))⟫

abbrev signatureForB (a b text ttp sid : Bytes) : Bytes :=
  ⟪b, sid, sign_u(⟪ct a b text ttp, pub "1"⟫, sk(a))⟫

abbrev abortForB (a b text ttp sid : Bytes) : Bytes :=
  ⟪b, sid, sign_u(sign_u(⟪ct a b text ttp, a, b, pub "abort"⟫, sk(a)),
    sk(⟪pub "TTP", ttp⟫))⟫

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es) (hl : LinearE es)

include hes hl in
theorem honestResponderProgress (progress : progress_111111211_to_111111211111111111_or_111111211111121 (build es))
    {p : List (Entry Fact Action)} {σ : event_StartB_A_B_A_B_TEXT_TTP_TTP_sidb1111112111.Vars} {hs : List Nat}
    (hStart : StepAt rules es p event_StartB_A_B_A_B_TEXT_TTP_TTP_sidb1111112111 σ hs) :
    (∃ j, ActionAt (build es) j (LAction.user (Action.ContractB σ.A σ.B (ct σ.A σ.B σ.TEXT σ.TTP) σ.sidb))) ∨
    (∃ j mid, ActionAt (build es) j (LAction.user (Action.Send mid (resolveB σ.A σ.B σ.TEXT σ.TTP σ.sidb)))) := by
  obtain ⟨_, -, store⟩ := prem0_stored hStart rfl
  obtain ⟨p1, σ1, hs1, h1, rfl, e1⟩ := origin_State_1111112111 hes store
  obtain ⟨_, -, store⟩ := prem0_stored h1 rfl
  obtain ⟨p2, σ2, hs2, h2, rfl, e2⟩ := origin_State_111111211 hes store
  have began := act_of_step trace_disjoint h2 (List.mem_cons_self ..)
  simp only [e2, e1] at began
  clear e1 e2 h1 h2
  rcases progress _ _ began with ⟨_, reached⟩ | ⟨_, reached⟩
  · apply Or.inl
    obtain ⟨pEnd, rEnd, σEnd, hsEnd, hEnd, rfl, hm⟩ := step_of trace_disjoint hes reached
    rule_cases mem_rules hEnd.mem at hm
    simp at hm
    obtain ⟨_, -, store⟩ := prem0_stored hEnd rfl
    obtain ⟨p1, σ1, hs1, h1, rfl, e1⟩ := origin_State_11111121111111111 hes store
    obtain ⟨_, -, store⟩ := prem0_stored h1 rfl
    obtain ⟨p2, σ2, hs2, h2, rfl, e2⟩ := origin_State_1111112111111111 hes store
    obtain ⟨_, -, store⟩ := prem0_stored h2 rfl
    obtain ⟨p3, σ3, hs3, h3, rfl, e3⟩ := origin_State_111111211111111 hes store
    obtain ⟨_, -, store⟩ := prem0_stored h3 rfl
    obtain ⟨p4, σ4, hs4, h4, rfl, e4⟩ := origin_State_1111112111111 hes store
    obtain ⟨_, -, store⟩ := prem0_stored h4 rfl
    obtain ⟨p5, σ5, hs5, h5, rfl, e5⟩ := origin_State_111111211111 hes store
    obtain ⟨_, -, store⟩ := prem0_stored h5 rfl
    obtain ⟨p6, σ6, hs6, h6, rfl, e6⟩ := origin_State_11111121111 hes store
    have same := event_StartB_A_B_A_B_TEXT_TTP_TTP_sidb1111112111.unique_prog_111111211 hes hl h6 hStart (by simp only [e6, e5, e4, e3, e2, e1]; exact hm.symm)
    have eqs := (h6.conc_eq hStart same 0 (by simp) (by simp))
    simp at eqs
    have seen := act_of_step trace_disjoint h2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨v3_0, v3_1, v3_2, v3_3, -, -, -, v3_7⟩ := e3
    obtain ⟨v4_0, v4_1, v4_2, v4_3, -, -, -, v4_7⟩ := e4
    obtain ⟨v5_0, v5_1, v5_2, v5_3, -, -, -, v5_7⟩ := e5
    obtain ⟨v6_0, v6_1, v6_2, v6_3, -, -, -, v6_7⟩ := e6
    obtain ⟨v7_0, v7_1, v7_2, v7_3, -, -, -, v7_7⟩ := eqs
    rw [← v3_0, ← v3_1, ← v3_2, ← v3_3, ← v3_7, ← v4_0, ← v4_1, ← v4_2, ← v4_3, ← v4_7, ← v5_0, ← v5_1, ← v5_2, ← v5_3, ← v5_7, ← v6_0, ← v6_1, ← v6_2, ← v6_3, ← v6_7, v7_0, v7_1, v7_2, v7_3, v7_7] at seen
    exact ⟨_, seen⟩
  · apply Or.inr
    obtain ⟨pEnd, rEnd, σEnd, hsEnd, hEnd, rfl, hm⟩ := step_of trace_disjoint hes reached
    rule_cases mem_rules hEnd.mem at hm
    simp at hm
    obtain ⟨_, -, -, store⟩ := premK hEnd 1 rfl
    obtain ⟨p1, σ1, hs1, h1, rfl, e1⟩ := origin_State_1111112111111 hes store
    obtain ⟨_, -, store⟩ := prem0_stored h1 rfl
    obtain ⟨p2, σ2, hs2, h2, rfl, e2⟩ := origin_State_111111211111 hes store
    obtain ⟨_, -, store⟩ := prem0_stored h2 rfl
    obtain ⟨p3, σ3, hs3, h3, rfl, e3⟩ := origin_State_11111121111 hes store
    have same := event_StartB_A_B_A_B_TEXT_TTP_TTP_sidb1111112111.unique_prog_111111211 hes hl h3 hStart (by simp only [e3, e2, e1]; exact hm.symm)
    have eqs := (h3.conc_eq hStart same 0 (by simp) (by simp))
    simp at eqs
    have seen := act_of_step trace_disjoint hEnd (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨v1_0, v1_1, v1_2, v1_3, -, -, -, v1_7⟩ := e1
    obtain ⟨v2_0, v2_1, v2_2, v2_3, -, -, -, v2_7⟩ := e2
    obtain ⟨v3_0, v3_1, v3_2, v3_3, -, -, -, v3_7⟩ := e3
    obtain ⟨v4_0, v4_1, v4_2, v4_3, -, -, -, v4_7⟩ := eqs
    rw [← v1_0, ← v1_1, ← v1_2, ← v1_3, ← v1_7, ← v2_0, ← v2_1, ← v2_2, ← v2_3, ← v2_7, ← v3_0, ← v3_1, ← v3_2, ← v3_3, ← v3_7, v4_0, v4_1, v4_2, v4_3, v4_7] at seen
    exact ⟨_, _, seen⟩

include hes hl in
theorem honestAbortBReceipt (progress : progress_11111121111112111_to_1111112111111211111 (build es))
    {p : List (Entry Fact Action)} {σ : in_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__1111112111111211.Vars} {hs : List Nat}
    (hStart : StepAt rules es p in_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__1111112111111211 σ hs) :
    ∃ j, ActionAt (build es) j (LAction.user (Action.AbortB σ.A σ.B (ct σ.A σ.B σ.TEXT σ.TTP) σ.sidb)) := by
  have began := act_of_step trace_disjoint hStart (List.mem_cons_self ..)
  obtain ⟨_, reached⟩ := progress _ _ began
  obtain ⟨pEnd, rEnd, σEnd, hsEnd, hEnd, rfl, hm⟩ := step_of trace_disjoint hes reached
  rule_cases mem_rules hEnd.mem at hm
  simp at hm
  obtain ⟨_, -, store⟩ := prem0_stored hEnd rfl
  obtain ⟨p1, σ1, hs1, h1, rfl, e1⟩ := origin_State_111111211111121111 hes store
  obtain ⟨_, -, store⟩ := prem0_stored h1 rfl
  obtain ⟨p2, σ2, hs2, h2, rfl, e2⟩ := origin_State_11111121111112111 hes store
  have same := in_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__1111112111111211.unique_prog_11111121111112111 hes hl h2 hStart (by simp only [e2, e1]; exact hm.symm)
  have eqs := (h2.conc_eq hStart same 0 (by simp) (by simp))
  simp at eqs
  have seen := act_of_step trace_disjoint h1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨v2_0, v2_1, v2_2, v2_3, -, -, -, -, v2_8⟩ := e2
  obtain ⟨v3_0, v3_1, v3_2, v3_3, -, -, -, -, v3_8⟩ := eqs
  rw [← v2_0, ← v2_1, ← v2_2, ← v2_3, ← v2_8, v3_0, v3_1, v3_2, v3_3, v3_8] at seen
  exact ⟨_, seen⟩

include hes hl in
theorem honestContractBReceipt (progress : progress_11111121111112121_to_1111112111111212111 (build es))
    {p : List (Entry Fact Action)} {σ : in_r_B_sidb_sign_A_B_TEXT_TTP_TTP_1_sk_A_1111112111111212.Vars} {hs : List Nat}
    (hStart : StepAt rules es p in_r_B_sidb_sign_A_B_TEXT_TTP_TTP_1_sk_A_1111112111111212 σ hs) :
    ∃ j, ActionAt (build es) j (LAction.user (Action.ContractB σ.A σ.B (ct σ.A σ.B σ.TEXT σ.TTP) σ.sidb)) := by
  have began := act_of_step trace_disjoint hStart (List.mem_cons_self ..)
  obtain ⟨_, reached⟩ := progress _ _ began
  obtain ⟨pEnd, rEnd, σEnd, hsEnd, hEnd, rfl, hm⟩ := step_of trace_disjoint hes reached
  rule_cases mem_rules hEnd.mem at hm
  simp at hm
  obtain ⟨_, -, store⟩ := prem0_stored hEnd rfl
  obtain ⟨p1, σ1, hs1, h1, rfl, e1⟩ := origin_State_111111211111121211 hes store
  obtain ⟨_, -, store⟩ := prem0_stored h1 rfl
  obtain ⟨p2, σ2, hs2, h2, rfl, e2⟩ := origin_State_11111121111112121 hes store
  have same := in_r_B_sidb_sign_A_B_TEXT_TTP_TTP_1_sk_A_1111112111111212.unique_prog_11111121111112121 hes hl h2 hStart (by simp only [e2, e1]; exact hm.symm)
  have eqs := (h2.conc_eq hStart same 0 (by simp) (by simp))
  simp at eqs
  have seen := act_of_step trace_disjoint h1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨v2_0, v2_1, v2_2, v2_3, -, -, -, -, v2_8⟩ := e2
  obtain ⟨v3_0, v3_1, v3_2, v3_3, -, -, -, -, v3_8⟩ := eqs
  rw [← v2_0, ← v2_1, ← v2_2, ← v2_3, ← v2_8, v3_0, v3_1, v3_2, v3_3, v3_8] at seen
  exact ⟨_, seen⟩

include hes hl in
theorem simulatedResponderProgress (progress : progress_111111221_to_111111221111111111_or_111111221111121 (build es))
    {p : List (Entry Fact Action)} {σ : event_StartB_A_B_A_B_TEXT_TTP_TTP_sidb1111112211.Vars} {hs : List Nat}
    (hStart : StepAt rules es p event_StartB_A_B_A_B_TEXT_TTP_TTP_sidb1111112211 σ hs) :
    (∃ j, ActionAt (build es) j (LAction.user (Action.ContractB σ.A σ.B (ct σ.A σ.B σ.TEXT σ.TTP) σ.sidb))) ∨
    (∃ j mid, ActionAt (build es) j (LAction.user (Action.Send mid (resolveFakeB σ.A σ.B σ.TEXT σ.TTP σ.sidb)))) := by
  obtain ⟨_, -, store⟩ := prem0_stored hStart rfl
  obtain ⟨p1, σ1, hs1, h1, rfl, e1⟩ := origin_State_1111112211 hes store
  obtain ⟨_, -, store⟩ := prem0_stored h1 rfl
  obtain ⟨p2, σ2, hs2, h2, rfl, e2⟩ := origin_State_111111221 hes store
  have began := act_of_step trace_disjoint h2 (List.mem_cons_self ..)
  simp only [e2, e1] at began
  clear e1 e2 h1 h2
  rcases progress _ _ began with ⟨_, reached⟩ | ⟨_, reached⟩
  · apply Or.inl
    obtain ⟨pEnd, rEnd, σEnd, hsEnd, hEnd, rfl, hm⟩ := step_of trace_disjoint hes reached
    rule_cases mem_rules hEnd.mem at hm
    simp at hm
    obtain ⟨_, -, store⟩ := prem0_stored hEnd rfl
    obtain ⟨p1, σ1, hs1, h1, rfl, e1⟩ := origin_State_11111122111111111 hes store
    obtain ⟨_, -, store⟩ := prem0_stored h1 rfl
    obtain ⟨p2, σ2, hs2, h2, rfl, e2⟩ := origin_State_1111112211111111 hes store
    obtain ⟨_, -, store⟩ := prem0_stored h2 rfl
    obtain ⟨p3, σ3, hs3, h3, rfl, e3⟩ := origin_State_111111221111111 hes store
    obtain ⟨_, -, store⟩ := prem0_stored h3 rfl
    obtain ⟨p4, σ4, hs4, h4, rfl, e4⟩ := origin_State_1111112211111 hes store
    obtain ⟨_, -, store⟩ := prem0_stored h4 rfl
    obtain ⟨p5, σ5, hs5, h5, rfl, e5⟩ := origin_State_111111221111 hes store
    obtain ⟨_, -, store⟩ := prem0_stored h5 rfl
    obtain ⟨p6, σ6, hs6, h6, rfl, e6⟩ := origin_State_11111122111 hes store
    have same := event_StartB_A_B_A_B_TEXT_TTP_TTP_sidb1111112211.unique_prog_111111221 hes hl h6 hStart (by simp only [e6, e5, e4, e3, e2, e1]; exact hm.symm)
    have eqs := (h6.conc_eq hStart same 0 (by simp) (by simp))
    simp at eqs
    have seen := act_of_step trace_disjoint h2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨v3_0, v3_1, v3_2, v3_3, -, -, -, v3_7⟩ := e3
    obtain ⟨v4_0, v4_1, v4_2, v4_3, -, -, -, v4_7⟩ := e4
    obtain ⟨v5_0, v5_1, v5_2, v5_3, -, -, -, v5_7⟩ := e5
    obtain ⟨v6_0, v6_1, v6_2, v6_3, -, -, -, v6_7⟩ := e6
    obtain ⟨v7_0, v7_1, v7_2, v7_3, -, -, -, v7_7⟩ := eqs
    rw [← v3_0, ← v3_1, ← v3_2, ← v3_3, ← v3_7, ← v4_0, ← v4_1, ← v4_2, ← v4_3, ← v4_7, ← v5_0, ← v5_1, ← v5_2, ← v5_3, ← v5_7, ← v6_0, ← v6_1, ← v6_2, ← v6_3, ← v6_7, v7_0, v7_1, v7_2, v7_3, v7_7] at seen
    exact ⟨_, seen⟩
  · apply Or.inr
    obtain ⟨pEnd, rEnd, σEnd, hsEnd, hEnd, rfl, hm⟩ := step_of trace_disjoint hes reached
    rule_cases mem_rules hEnd.mem at hm
    simp at hm
    obtain ⟨_, -, -, store⟩ := premK hEnd 1 rfl
    obtain ⟨p1, σ1, hs1, h1, rfl, e1⟩ := origin_State_1111112211111 hes store
    obtain ⟨_, -, store⟩ := prem0_stored h1 rfl
    obtain ⟨p2, σ2, hs2, h2, rfl, e2⟩ := origin_State_111111221111 hes store
    obtain ⟨_, -, store⟩ := prem0_stored h2 rfl
    obtain ⟨p3, σ3, hs3, h3, rfl, e3⟩ := origin_State_11111122111 hes store
    have same := event_StartB_A_B_A_B_TEXT_TTP_TTP_sidb1111112211.unique_prog_111111221 hes hl h3 hStart (by simp only [e3, e2, e1]; exact hm.symm)
    have eqs := (h3.conc_eq hStart same 0 (by simp) (by simp))
    simp at eqs
    have seen := act_of_step trace_disjoint hEnd (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨v1_0, v1_1, v1_2, v1_3, -, -, -, v1_7⟩ := e1
    obtain ⟨v2_0, v2_1, v2_2, v2_3, -, -, -, v2_7⟩ := e2
    obtain ⟨v3_0, v3_1, v3_2, v3_3, -, -, -, v3_7⟩ := e3
    obtain ⟨v4_0, v4_1, v4_2, v4_3, -, -, -, v4_7⟩ := eqs
    rw [← v1_0, ← v1_1, ← v1_2, ← v1_3, ← v1_7, ← v2_0, ← v2_1, ← v2_2, ← v2_3, ← v2_7, ← v3_0, ← v3_1, ← v3_2, ← v3_3, ← v3_7, v4_0, v4_1, v4_2, v4_3, v4_7] at seen
    exact ⟨_, _, seen⟩

include hes hl in
theorem simulatedAbortBReceipt (progress : progress_11111122111112111_to_1111112211111211111 (build es))
    {p : List (Entry Fact Action)} {σ : in_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__1111112211111211.Vars} {hs : List Nat}
    (hStart : StepAt rules es p in_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__1111112211111211 σ hs) :
    ∃ j, ActionAt (build es) j (LAction.user (Action.AbortB σ.A σ.B (ct σ.A σ.B σ.TEXT σ.TTP) σ.sidb)) := by
  have began := act_of_step trace_disjoint hStart (List.mem_cons_self ..)
  obtain ⟨_, reached⟩ := progress _ _ began
  obtain ⟨pEnd, rEnd, σEnd, hsEnd, hEnd, rfl, hm⟩ := step_of trace_disjoint hes reached
  rule_cases mem_rules hEnd.mem at hm
  simp at hm
  obtain ⟨_, -, store⟩ := prem0_stored hEnd rfl
  obtain ⟨p1, σ1, hs1, h1, rfl, e1⟩ := origin_State_111111221111121111 hes store
  obtain ⟨_, -, store⟩ := prem0_stored h1 rfl
  obtain ⟨p2, σ2, hs2, h2, rfl, e2⟩ := origin_State_11111122111112111 hes store
  have same := in_r_B_sidb_signsign_A_B_TEXT_TTP_TTP_A_B_abort_sk_A__sk_TTP_TTP__1111112211111211.unique_prog_11111122111112111 hes hl h2 hStart (by simp only [e2, e1]; exact hm.symm)
  have eqs := (h2.conc_eq hStart same 0 (by simp) (by simp))
  simp at eqs
  have seen := act_of_step trace_disjoint h1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨v2_0, v2_1, v2_2, v2_3, -, -, -, -, v2_8⟩ := e2
  obtain ⟨v3_0, v3_1, v3_2, v3_3, -, -, -, -, v3_8⟩ := eqs
  rw [← v2_0, ← v2_1, ← v2_2, ← v2_3, ← v2_8, v3_0, v3_1, v3_2, v3_3, v3_8] at seen
  exact ⟨_, seen⟩

include hes hl in
theorem simulatedContractBReceipt (progress : progress_11111122111112121_to_1111112211111212111 (build es))
    {p : List (Entry Fact Action)} {σ : in_r_B_sidb_sign_A_B_TEXT_TTP_TTP_1_sk_A_1111112211111212.Vars} {hs : List Nat}
    (hStart : StepAt rules es p in_r_B_sidb_sign_A_B_TEXT_TTP_TTP_1_sk_A_1111112211111212 σ hs) :
    ∃ j, ActionAt (build es) j (LAction.user (Action.ContractB σ.A σ.B (ct σ.A σ.B σ.TEXT σ.TTP) σ.sidb)) := by
  have began := act_of_step trace_disjoint hStart (List.mem_cons_self ..)
  obtain ⟨_, reached⟩ := progress _ _ began
  obtain ⟨pEnd, rEnd, σEnd, hsEnd, hEnd, rfl, hm⟩ := step_of trace_disjoint hes reached
  rule_cases mem_rules hEnd.mem at hm
  simp at hm
  obtain ⟨_, -, store⟩ := prem0_stored hEnd rfl
  obtain ⟨p1, σ1, hs1, h1, rfl, e1⟩ := origin_State_111111221111121211 hes store
  obtain ⟨_, -, store⟩ := prem0_stored h1 rfl
  obtain ⟨p2, σ2, hs2, h2, rfl, e2⟩ := origin_State_11111122111112121 hes store
  have same := in_r_B_sidb_sign_A_B_TEXT_TTP_TTP_1_sk_A_1111112211111212.unique_prog_11111122111112121 hes hl h2 hStart (by simp only [e2, e1]; exact hm.symm)
  have eqs := (h2.conc_eq hStart same 0 (by simp) (by simp))
  simp at eqs
  have seen := act_of_step trace_disjoint h1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨v2_0, v2_1, v2_2, v2_3, -, -, -, -, v2_8⟩ := e2
  obtain ⟨v3_0, v3_1, v3_2, v3_3, -, -, -, -, v3_8⟩ := eqs
  rw [← v2_0, ← v2_1, ← v2_2, ← v2_3, ← v2_8, v3_0, v3_1, v3_2, v3_3, v3_8] at seen
  exact ⟨_, seen⟩

include hes hl in
theorem abortReply (progress : progress_111112111111_to_1111121111111 (build es))
    {p : List (Entry Fact Action)} {σ : in_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__11111211111.Vars} {hs : List Nat}
    (hStart : StepAt rules es p in_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__11111211111 σ hs) :
    ∃ j mid, ActionAt (build es) j (LAction.user (Action.Send mid (abortForB σ.A σ.B σ.TEXT σ.TTP σ.sidb))) := by
  have began := act_of_step trace_disjoint hStart (List.mem_cons_self ..)
  obtain ⟨_, reached⟩ := progress _ _ began
  obtain ⟨pEnd, rEnd, σEnd, hsEnd, hEnd, rfl, hm⟩ := step_of trace_disjoint hes reached
  rule_cases mem_rules hEnd.mem at hm
  simp at hm
  obtain ⟨_, -, -, store⟩ := premK hEnd 1 rfl
  obtain ⟨p1, σ1, hs1, h1, rfl, e1⟩ := origin_State_111112111111 hes store
  have same := in_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__11111211111.unique_prog_111112111111 hes hl h1 hStart (by simp only [e1]; exact hm.symm)
  have eqs := (h1.conc_eq hStart same 0 (by simp) (by simp))
  simp at eqs
  have seen := act_of_step trace_disjoint hEnd (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  obtain ⟨v1_0, v1_1, v1_2, v1_3, -, -, -, -, -, -, v1_10⟩ := e1
  obtain ⟨v2_0, v2_1, v2_2, v2_3, -, -, -, -, -, -, v2_10⟩ := eqs
  rw [← v1_0, ← v1_1, ← v1_2, ← v1_3, ← v1_10, v2_0, v2_1, v2_2, v2_3, v2_10] at seen
  exact ⟨_, _, seen⟩

include hes hl in
theorem signatureReply (progress : progress_1111122111111_to_111112211111111 (build es))
    {p : List (Entry Fact Action)} {σ : in_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__111112211111.Vars} {hs : List Nat}
    (hStart : StepAt rules es p in_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__111112211111 σ hs) :
    ∃ j mid, ActionAt (build es) j (LAction.user (Action.Send mid (signatureForB σ.A σ.B σ.TEXT σ.TTP σ.sidb))) := by
  have began := act_of_step trace_disjoint hStart (List.mem_cons_self ..)
  obtain ⟨_, reached⟩ := progress _ _ began
  obtain ⟨pEnd, rEnd, σEnd, hsEnd, hEnd, rfl, hm⟩ := step_of trace_disjoint hes reached
  rule_cases mem_rules hEnd.mem at hm
  simp at hm
  obtain ⟨_, -, store⟩ := prem0_stored hEnd rfl
  obtain ⟨p1, σ1, hs1, h1, rfl, e1⟩ := origin_State_11111221111111 hes store
  obtain ⟨_, -, -, store⟩ := premK h1 1 rfl
  obtain ⟨p2, σ2, hs2, h2, rfl, e2⟩ := origin_State_1111122111111 hes store
  have same := in_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__111112211111.unique_prog_1111122111111 hes hl h2 hStart (by simp only [e2, e1]; exact hm.symm)
  have eqs := (h2.conc_eq hStart same 0 (by simp) (by simp))
  simp at eqs
  have seen := act_of_step trace_disjoint h1 (List.mem_cons_self ..)
  obtain ⟨v2_0, v2_1, v2_2, v2_3, -, -, -, -, -, -, v2_10⟩ := e2
  obtain ⟨v3_0, v3_1, v3_2, v3_3, -, -, -, -, -, -, v3_10⟩ := eqs
  rw [← v2_0, ← v2_1, ← v2_2, ← v2_3, ← v2_10, v3_0, v3_1, v3_2, v3_3, v3_10] at seen
  exact ⟨_, _, seen⟩

include hes hl in
theorem convertedReply (progress : progress_111112221_to_111112221111 (build es))
    {p : List (Entry Fact Action)} {σ : in_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__11111222.Vars} {hs : List Nat}
    (hStart : StepAt rules es p in_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__11111222 σ hs) :
    ∃ j mid, ActionAt (build es) j (LAction.user (Action.Send mid (signatureForB σ.A σ.B σ.TEXT σ.TTP σ.sidb))) := by
  have began := act_of_step trace_disjoint hStart (List.mem_cons_self ..)
  obtain ⟨_, reached⟩ := progress _ _ began
  obtain ⟨pEnd, rEnd, σEnd, hsEnd, hEnd, rfl, hm⟩ := step_of trace_disjoint hes reached
  rule_cases mem_rules hEnd.mem at hm
  simp at hm
  obtain ⟨_, -, store⟩ := prem0_stored hEnd rfl
  obtain ⟨p1, σ1, hs1, h1, rfl, e1⟩ := origin_State_11111222111 hes store
  obtain ⟨_, -, -, store⟩ := premK h1 1 rfl
  obtain ⟨p2, σ2, hs2, h2, rfl, e2⟩ := origin_State_1111122211 hes store
  obtain ⟨_, -, store⟩ := prem0_stored h2 rfl
  obtain ⟨p3, σ3, hs3, h3, rfl, e3⟩ := origin_State_111112221 hes store
  have same := in_r_TTP_TTP_sidb_aenc_pcssign_A_B_TEXT_TTP_TTP_1_sk_A_pk_B_pk_TTP_TTP__sign_A_B_TEXT_TTP_TTP_2_sk_B_pk_TTP_TTP__11111222.unique_prog_111112221 hes hl h3 hStart (by simp only [e3, e2, e1]; exact hm.symm)
  have eqs := (h3.conc_eq hStart same 0 (by simp) (by simp))
  simp at eqs
  have seen := act_of_step trace_disjoint h1 (List.mem_cons_self ..)
  obtain ⟨v2_0, v2_1, v2_2, v2_3, -, -, -, -, v2_8⟩ := e2
  obtain ⟨v3_0, v3_1, v3_2, v3_3, -, -, -, v3_7⟩ := e3
  obtain ⟨v4_0, v4_1, v4_2, v4_3, -, -, -, v4_7⟩ := eqs
  rw [← v2_0, ← v2_1, ← v2_2, ← v2_3, ← v2_8, ← v3_0, ← v3_1, ← v3_2, ← v3_3, ← v3_7, v4_0, v4_1, v4_2, v4_3, v4_7, conv_eval] at seen
  exact ⟨_, _, seen⟩

end GJMLocks
