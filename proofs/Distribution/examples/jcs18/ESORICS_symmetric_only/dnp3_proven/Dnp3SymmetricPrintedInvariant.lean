import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_proven.Theory
import Distribution.examples.jcs18.ESORICS_symmetric_only.dnp3_proven.Dnp3PrintedProofCommands
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.TraceInvU

/-! The printed symmetric DNP3 rules expand the message abbreviations and
flatten their right-nested tuples. The unchanged declarations come from the
original symmetric proof. The rule cases below use the printed message shapes. -/

open DY Tamarin
open Tamarin.Notation

namespace DNP3_proven

set_option maxHeartbeats 1400000

run_cmd Dnp3PrintedProofCommands.declarations "#tamarin_proof_traces roles [(\"hmac\", Tamarin.Role.macR)]" "-- `autoP`: publishability from the hypotheses, public names and variables, fresh values, tuples,"

theorem tpc {a b : Bytes} {rest : List Bytes} {tr : ProofTrace} (ha : a.Publishable tr)
    (hr : (tuple sig (b :: rest)).Publishable tr) : (tuple sig (a :: b :: rest)).Publishable tr :=
  show (tuple sig [a, tuple sig (b :: rest)]).Publishable tr from tp2 ha hr

theorem tuple_tail_pub {a b : Bytes} {rest : List Bytes} {tr : ProofTrace}
    (h : (tuple sig (a :: b :: rest)).Publishable tr) : (tuple sig (b :: rest)).Publishable tr :=
  tuple_args_publishable sig_known rfl (show (tuple sig [a, tuple sig (b :: rest)]).Publishable tr from h)
    (by simp) _ (by simp)

theorem wfr_flat {a b : Bytes} {rest : List Bytes} {tr : ProofTrace} (h : (tuple sig (a :: b :: rest)).Publishable tr) :
    ∀ x, tuple sig (pub "WaitForReply" :: a :: b :: rest) = ⟪pub "WaitForReply", x⟫ → x.Publishable tr := by
  intro x hx
  obtain ⟨-, rfl⟩ := pair_inj (show ⟪pub "WaitForReply", tuple sig (a :: b :: rest)⟫ = ⟪pub "WaitForReply", x⟫ from hx)
  exact h

run_cmd Dnp3PrintedProofCommands.declarations "syntax \"autoP\" : tactic" "set_option hygiene false in\nmacro_rules\n  | `(tactic| autoP) => `(tactic| first"

set_option hygiene false in
macro_rules
  | `(tactic| autoP) => `(tactic| first
    | with_reducible exact pub_publishable _ _
    | with_reducible exact Bytes.Publishable.mono_fast _ _ _ hle (by with_reducible assumption)
    | with_reducible assumption
    | with_reducible exact fresh_pub (lift3 hle (hfr _ (by decide)))
    | (with_reducible apply tp5) <;> autoP
    | (with_reducible apply tp4) <;> autoP
    | (with_reducible apply tp3) <;> autoP
    | (with_reducible apply tp2) <;> autoP
    | (with_reducible apply tpc) <;> autoP
    | (with_reducible apply h_pub) <;> autoP
    | exact pv (by simp only [hwf]))

run_cmd Dnp3PrintedProofCommands.declarations "set_option hygiene false in\nmacro_rules\n  | `(tactic| autoI) => `(tactic| first" "theorem a2m_ok : RuleInvF A2_M_AC_Authentication_Challenge (fun _ _ => noL) := ⟨by"

theorem a2m_ok : RuleInvF A2_M_AC_Authentication_Challenge (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A2_M_AC_Authentication_Challenge
  obtain ⟨⟨h1, h2, -⟩, h4, -⟩ := hprems
  refine ⟨by simp [eventInv_mkInstance, A2_M_AC_Authentication_Challenge, ActInv.inv], fun tr' hle _ hlog => ?_⟩
  goalR A2_M_AC_Authentication_Challenge
  refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  all_goals first | autoP | (apply wfr_ok; autoP) | (apply wfr_flat; autoP)⟩

run_cmd Dnp3PrintedProofCommands.declarations "theorem u2_ok : RuleInvF U2_UKCRp_Key_Change_Reply (fun _ _ => noL) := ⟨by" "theorem a3c_ok : RuleInvF A3_C_AR_Authentication_Reply (fun _ _ => noL) := ⟨by"

theorem a3c_ok : RuleInvF A3_C_AR_Authentication_Reply (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A3_C_AR_Authentication_Reply
  obtain ⟨⟨h1, h2, -⟩, ⟨-, hpa, hlk⟩, ⟨-, hcI, hmI, hsk⟩, h5⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h5 (by simp) σ.CSQ (by simp)
  obtain ⟨uk, -, hso⟩ := hsk rfl
  rw [← hlk] at hso
  have hA : isPub σ.ASDU = true := by simp only [hwf]
  have hkey := sess_key (k := σ.CDSK_j_USR_O) (dir := pub "control") (.inl ⟨rfl, rfl⟩) hcI hmI hso
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A3_C_AR_Authentication_Reply, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨_, _, _, _, rfl, hcI, .inl ⟨rfl, _, _, rfl, hA⟩, hkey⟩
    · trivial
    · trivial
  goalR A3_C_AR_Authentication_Reply
  have hmac : (hmac(⟪σ.CSQ, ⟪σ.CSQ, σ.USR, σ.CD⟫, σ.ASDU⟫, σ.CDSK_j_USR_O)).Publishable tr' :=
    mac_send hle hcI (inv_of_pub (by autoP)) hkey hpa
      ⟨tr.length, actionAt_of_loggedAt hlog (by simp [A3_C_AR_Authentication_Reply])⟩ (fun _ h => normal_mac hA h)
  refine ⟨⟨⟨?_, ?_, wfr_pub⟩, ⟨?_, ?_⟩⟩, tp3 (by autoP) (by autoP) hmac⟩ <;> autoP⟩

run_cmd Dnp3PrintedProofCommands.declarations "theorem a3cAgg_ok : RuleInvF A3_C_AR_Authentication_Aggressive (fun _ _ => noL) := ⟨by" "theorem a4cWait_ok : RuleInvF A4_waiting_receive_C_AC_aggressive (fun _ _ => noL) := ⟨by"

theorem a4cWait_ok : RuleInvF A4_waiting_receive_C_AC_aggressive (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A4_waiting_receive_C_AC_aggressive
  obtain ⟨⟨h1, h2, h3, -⟩, ⟨-, -, -, -⟩, ⟨-, hpa, hlk⟩, ⟨-, hcI, hmI, hsk⟩, h5, hIn⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h2 (by simp) σ.CSQ (by simp)
  have ha := tuple_tail_pub h2
  obtain ⟨uk, hUK, hso⟩ := hsk rfl
  rw [← hlk] at hUK hso
  have hA : isPub σ.ASDU = true := by simp only [hwf]
  have hmp := tuple_args_publishable sig_known rfl hIn (by simp) _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A4_waiting_receive_C_AC_aggressive, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨σ.CDSK_j_USR_O, σ.MDSK_j_USR_O, by simp [A4_waiting_receive_C_AC_aggressive], uk, σ.CDSK_j_USR_O, hUK, hcI,
        .inl ⟨rfl, rfl⟩,
        recv_key (.inl ⟨rfl, rfl⟩) hcI hmI hso hpa hmp (fun _ h => agg_sent hA h)⟩
    all_goals trivial
  goalR A4_waiting_receive_C_AC_aggressive
  refine ⟨?_, ?_, ?_, ?_⟩ <;> autoP⟩

run_cmd Dnp3PrintedProofCommands.declarations "theorem aOutTimeout_ok : RuleInvF A_OutstationWaitForReply_TimeoutorError (fun _ _ => noL) := ⟨by" "theorem a3m_ok : RuleInvF A3_M_AR_Authentication_Reply (fun _ _ => noL) := ⟨by"

theorem a3m_ok : RuleInvF A3_M_AR_Authentication_Reply (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR A3_M_AR_Authentication_Reply
  obtain ⟨⟨h1, h2, h3, -⟩, ⟨-, hpa, hlk⟩, ⟨-, hcI, hmI, hsk⟩, h6⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h6 (by simp) σ.CSQ (by simp)
  obtain ⟨uk, -, hso⟩ := hsk rfl
  rw [← hlk] at hso
  have hA : isPub σ.ASDU = true := by simp only [hwf]
  have hkey := sess_key (k := σ.MDSK_j_USR_O) (dir := pub "monitor") (.inr ⟨rfl, rfl⟩) hcI hmI hso
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [A3_M_AR_Authentication_Reply, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨_, _, _, _, rfl, hmI, .inl ⟨rfl, _, _, rfl, hA⟩, hkey⟩
    · trivial
    · trivial
  goalR A3_M_AR_Authentication_Reply
  have hmac : (hmac(⟪σ.CSQ, ⟪σ.CSQ, σ.USR, σ.CD⟫, σ.ASDU⟫, σ.MDSK_j_USR_O)).Publishable tr' :=
    mac_send hle hmI (inv_of_pub (by autoP)) hkey hpa
      ⟨tr.length, actionAt_of_loggedAt hlog (by simp [A3_M_AR_Authentication_Reply])⟩ (fun _ h => normal_mac hA h)
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩, tp3 (by autoP) (by autoP) hmac⟩ <;> autoP⟩

run_cmd Dnp3PrintedProofCommands.declarations "theorem a3mAgg_ok : RuleInvF A3_M_AR_Authentication_Aggressive (fun _ _ => noL) := ⟨by" "theorem s3_ok : RuleInvF S3_SKC_session_key_change s3L := ⟨by"

theorem s3_ok : RuleInvF S3_SKC_session_key_change s3L := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR S3_SKC_session_key_change
  obtain ⟨⟨h1, h2, -⟩, ⟨-, hpa, hlk⟩, ⟨a, u, o, hk⟩, h3⟩ := hprems
  have hq := tuple_args_publishable sig_known rfl h3 (by simp) σ.KSQ (by simp)
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro x hx
    simp only [S3_SKC_session_key_change, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    all_goals try trivial
    show srcOk σ.linkid σ.UK_i_USR_O tr
    rw [hlk]
    exact .inr ⟨_, a, u, o, o, hk.2.2.2.2, hk.2.2.2.1, hk.2.2.2.1, .inl rfl⟩
  goalR S3_SKC_session_key_change
  have he := Trace.erase.mono _ _ hle
  have f0 := lift3 hle (hfr 0 (by decide))
  have f1 := lift3 hle (hfr 1 (by decide))
  have f2 : fr[2].Publishable tr' := fresh_pub (lift3 hle (hfr 2 (by decide)))
  have hl0 : fr[0].label tr' = cdLabel fr[0] σ.UK_i_USR_O := f0.2.1
  have hl1 : fr[1].label tr' = mdLabel fr[1] σ.UK_i_USR_O := f1.2.1
  have hu0 : fr[0].HasUsage (skUsage (pub "control") σ.linkid) tr' := f0.2.2
  have hu1 : fr[1].HasUsage (skUsage (pub "monitor") σ.linkid) tr' := f1.2.2
  have hk' := ukI_later hle hk
  rw [← hlk] at hk'
  have hn : ∃ k', logged tr'.erase (Action.NewSKs σ.linkid σ.UK_i_USR_O fr[0] k') :=
    ⟨fr[1], tr.length, actionAt_of_loggedAt hlog (by simp [S3_SKC_session_key_change] <;> first | rfl | exact ⟨rfl, rfl⟩)⟩
  have hsk : sessKeysOk (linkU σ.uid) (pub "OK") fr[0] fr[1] tr' := by
    refine ⟨pub_publishable _ _, f0.1, f1.1, fun _ => ⟨σ.UK_i_USR_O, ⟨tr.length, ?_⟩, .inr ⟨hl0, hl1, σ.linkid, ?_, hu0, hu1⟩⟩⟩
    · rw [← hlk]
      exact actionAt_of_loggedAt hlog (by simp [S3_SKC_session_key_change] <;> first | rfl | exact ⟨rfl, rfl⟩)
    · rw [← hlk]
      exact ⟨_, _, _, _, pairing_later he hpa, pairing_later he hpa, .inl rfl⟩
  refine ⟨⟨⟨?_, ?_, wfr_tag (by decide)⟩, hsk, ⟨_, f0.1, hl0⟩, ⟨_, f1.1, hl1⟩⟩, ?_⟩
  all_goals first
    | autoP
    | (with_reducible apply tp3) <;> first | autoP | exact senc_sk (s := ⟪σ.KSQ, σ.USR, σ.keystatus, σ.CD_j⟫) f0.1 hl0 hu0 f1.1 hl1 hu1 (by autoP) hk' hn⟩

theorem s4_ok : RuleInvF S4_SKS_session_key_status (fun _ _ => noL) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  unfoldR S4_SKS_session_key_status
  obtain ⟨⟨h1, h2, h3, -⟩, h4, h5, ⟨-, -, hlk⟩, hok, hIn⟩ := hprems
  have hm := tuple_args_publishable sig_known rfl h3 (by simp) σ.mCSQ (by simp)
  have hsenc := tuple_args_publishable sig_known rfl hIn (by simp) _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨hcI, hmI, hso, hsrc⟩ := sk_received hsenc hok
  have hSI := inv_of_pub hIn
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [S4_SKS_session_key_status, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    · show srcOk σ.linkid σ.UK_i_USR_O tr
      rw [hlk]
      rcases hok.2.2 with hc | ⟨l, a, u, o, o', hU, hpo, ho⟩
      · exact .inl hc
      · exact .inr ⟨l, a, u, o, o', hU.2.2.2.2, hU.2.2.2.1, hpo, ho⟩
    · refine ⟨?_, ?_⟩
      · rcases hso with ⟨-, -, hc⟩ | ⟨hcl, hml, -⟩
        · exact .inr hc
        · exact .inl ⟨hcI, hcl, hmI, hml⟩
      · rw [hlk]
        exact hsrc
  goalR S4_SKS_session_key_status
  have he := Trace.erase.mono _ _ hle
  have hsk : sessKeysOk (linkO σ.oid) (pub "OK") σ.CDSK_j_USR_O σ.MDSK_j_USR_O tr' := by
    refine ⟨pub_publishable _ _, Bytes.Invariant.mono_fast _ _ _ hle hcI, Bytes.Invariant.mono_fast _ _ _ hle hmI,
      fun _ => ⟨σ.UK_i_USR_O, ⟨tr.length, ?_⟩, sessOk_later hle hcI hmI hso⟩⟩
    rw [← hlk]
    exact actionAt_of_loggedAt hlog (by simp [S4_SKS_session_key_status])
  have hkey := sess_key (k := σ.MDSK_j_USR_O) (dir := pub "monitor") (.inr ⟨rfl, rfl⟩) hcI hmI hso
  have hsencN : ∀ x y : Bytes, senc(⟪σ.CDSK_j_USR_O, σ.MDSK_j_USR_O, ⟪σ.KSQ, σ.USR, σ.keystatus, σ.CD_j⟫⟫,
      σ.UK_i_USR_O) ≠ ⟪x, y⟫ := by
    intro x y h
    rw [esenc, tuple_cons sig_known rfl] at h
    exact absurd (node_inj h).1 (by decide)
  have hsencP : isPub (senc(⟪σ.CDSK_j_USR_O, σ.MDSK_j_USR_O, ⟪σ.KSQ, σ.USR, σ.keystatus, σ.CD_j⟫⟫,
      σ.UK_i_USR_O)) = false := by
    rw [esenc]; simp [isPub, bytes_disjoint.lit_node]
  have hmacS : (hmac(⟪σ.KSQ, σ.USR, senc(⟪σ.CDSK_j_USR_O, σ.MDSK_j_USR_O, ⟪σ.KSQ, σ.USR, σ.keystatus, σ.CD_j⟫⟫, σ.UK_i_USR_O)⟫, σ.MDSK_j_USR_O)).Publishable tr' := by
    refine mac_other (inv_of_pub (Bytes.Publishable.mono_fast _ _ _ hle hIn)) (Bytes.Invariant.mono_fast _ _ _ hle hmI) ?_ ?_
    · rcases hkey with hp | ⟨l0, hu, -⟩
      · exact .inl (Bytes.Publishable.mono_fast _ _ _ hle hp)
      · right; intro K l a u o h
        rw [← Bytes.usage.mono _ _ _ hle (Bytes.wellFormed_of_invariant _ _ hmI), hu] at h
        exact uk_ne_sk h.symm
    · intro d l
      refine ⟨fun c ac asdu hm' hp => ?_, fun c ch asdu hm' _ => ?_⟩
      · have ht := tuple_inj sig_known rfl (by simp) hm'
        simp only [List.cons.injEq, and_true] at ht
        rw [← ht.2.2, hsencP] at hp
        cases hp
      · exact (hsencN _ _ (t3_t4 hm').2.2).elim
  have hmacFlat : (hmac(⟪σ.KSQ, σ.USR, senc(⟪σ.CDSK_j_USR_O, σ.MDSK_j_USR_O, σ.KSQ, σ.USR, σ.keystatus, σ.CD_j⟫, σ.UK_i_USR_O)⟫, σ.MDSK_j_USR_O)).Publishable tr' := hmacS
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, hsk⟩, ?_⟩
  all_goals first | autoP | autoI⟩

run_cmd Dnp3PrintedProofCommands.declarations "def u3L (σ : U3_U4_U5_new_update_key.Vars) (i : Nat) : (Bytes → Label) × (Bytes → Usage) :=" "/-! ## The lemmas -/"

run_cmd Dnp3PrintedProofCommands.declarations "theorem link_eq {tr : ExecTrace} (hres : Restrictions tr) {l l' a u o o' : Bytes}" "/-- **`update_key_sourced`**, proven with Bob DyLean's methodology: an update key that a step uses"

run_cmd Dnp3PrintedProofCommands.declarations "theorem prefix_len {trP : ProofTrace} {i : Nat} {a : LAction Action} (h : ActionAt trP.erase i a) :" "/-- **`asdu_aliveness`**, proven with Bob DyLean's methodology: a received reply's MAC under an"

end DNP3_proven
