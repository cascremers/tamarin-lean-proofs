/-
  Design document §14 item 31, §16 (D70): `all_received_were_sent` and
  `all_received_were_sent_injective` of `examples/sapic/fast/SCADA/opc_ua_secure_conversation.spthy`,
  on Tamarin's translation of the processes, proven with Bob DyLean's methodology, without
  hypotheses.

  A session's encryption key `kEnc` is a fresh value of the step `p_1_` that starts the session, and
  so are its `a` and `b`: `p_1_` generates `prog`, `a`, `b`, `kSign`, `kEnc` at consecutive positions,
  so if `kEnc = freshAt n`, then `a = freshAt (n - 3)` and `b = freshAt (n - 2)` (`sess`). `kEnc` is
  secret and its encryption predicate (`encPredK`, which sees the key) says: the plaintext is
  `<seq, m, pad, mac>`, and `Sent(freshAt (n - 3), freshAt (n - 2), m)` was logged. `A` logs
  `Sent(a, b, m)` before it encrypts `m`. `B` decrypts with its session's `kEnc`, which the attacker
  does not know, so the encryption is honest, and `Sent(a, b, m)` was logged for `B`'s `a` and `b`
  (`Recv`'s invariant). Everything else is public (`kSign` too: the lemma does not need it secret).

  For injectivity, the encryption predicate also names the sequence number: `m` is the fresh value
  `freshAt q` of a step that logged `Seq_Sent(a, b, seq)` at `q + 1` (`seqAt`). Two receptions of `m`
  therefore log `Seq_Recv(a, b, seq)` for the same `a`, `b`, `seq`, which `B_Counter_No_Reuse` allows
  once (`all_received_were_sent_injective_proof`).
-/
import Distribution.examples.sapic.fast.SCADA.opc_ua_secure_conversation.Theory
import Distribution.examples.sapic.fast.SCADA.opc_ua_secure_conversation.SapicROpcUaProofs
import TamarinDyLean.ProtocolProofs.ProofSetup

set_option linter.unusedSimpArgs false

open DY Tamarin Tamarin.SapicR
open Tamarin.Notation

namespace OPC_UA_Secure_Communication

#tamarin_proof_traces

/-! ## Labels, usages and the encryption predicate -/

/-- The usage of a session's encryption key. -/
def kEncUsage : Usage := { type := "OpcUaKEnc", tag := "", data := none }

/-- `Sent(a, b, m)` is logged. -/
def sentL (a b m : Bytes) (tr : ExecTrace) : Prop := ∃ i, ActionAt tr i (LAction.user (Action.Sent a b m))

theorem sentL_later {a b m : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : sentL a b m tr1) :
    sentL a b m tr2 :=
  let ⟨i, hi⟩ := h; ⟨i, actionAt_later hle hi⟩

/-- `m` is a fresh value `freshAt q` of a step `eventSeqSent` (whose event is at `q + 1`), which logged
    `Seq_Sent(a, b, seq)`. -/
def seqAt (a b seq m : Bytes) (tr : ExecTrace) : Prop :=
  ∃ q, m = freshAt q ∧ ActionAt tr (q + 1) (LAction.user (Action.Seq_Sent a b seq))

theorem seqAt_later {a b seq m : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : seqAt a b seq m tr1) :
    seqAt a b seq m tr2 :=
  let ⟨q, hq, hi⟩ := h; ⟨q, hq, actionAt_later hle hi⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  encPredK k u pt tr := u = kEncUsage → ∀ n, k = freshAt n →
    ∃ seq m pad mac, pt = ⟪seq, m, pad, mac⟫ ∧ sentL (freshAt (n - 3)) (freshAt (n - 2)) m tr.erase ∧
      seqAt (freshAt (n - 3)) (freshAt (n - 2)) seq m tr.erase
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intros; assumption
  signPred_later := by intros; assumption
  hashPred_later := by intros; assumption
  encPredK_later := by
    refine Or.inr ?_
    intro _ _ _ k u pt tr1 tr2 _ _ hle h hu n hn
    obtain ⟨seq, m, pad, mac, he, hs, hq⟩ := h hu n hn
    exact ⟨seq, m, pad, mac, he, sentL_later (Trace.erase.mono _ _ hle) hs, seqAt_later (Trace.erase.mono _ _ hle) hq⟩

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A session's `a`, `b` and `kEnc` (fresh values of one step `p_1_`), and its public `kSign`. -/
def sess (a b kEnc kSign : Bytes) (tr : ProofTrace) : Prop :=
  (∃ n, kEnc = freshAt n ∧ a = freshAt (n - 3) ∧ b = freshAt (n - 2)) ∧
    kEnc.Invariant tr ∧ kEnc.label tr = Label.secret ∧ kEnc.HasUsage kEncUsage tr ∧ kSign.Publishable tr

theorem pub_later' {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : x.Publishable tr1) :
    x.Publishable tr2 :=
  Bytes.Publishable.mono_fast _ _ _ hle h

theorem sess_later {a b k s : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : sess a b k s tr1) :
    sess a b k s tr2 := by
  obtain ⟨hn, hk, hl, hu, hs⟩ := h
  obtain ⟨h1, h2, h3⟩ := lift3 hle ⟨hk, hl, hu⟩
  exact ⟨hn, h1, h2, h3, pub_later' hle hs⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .State_111111 _ a b k s | .Semistate_11111111 _ a b k s | .State_11111211 _ _ a b k s
    | .State_11111111 _ _ a b k s | .State_111111111 _ _ _ a b k s
    | .State_111112 _ a b k s | .Semistate_11111211 _ a b k s | .State_111112111 _ _ a b k s _ =>
        sess a b k s tr
    | .State_1111111111 _ _ _ _ a b k s seq => sess a b k s tr ∧ seq.Publishable tr
    | .State_111111111111 _ _ _ _ a b k s m seq =>
        (sess a b k s tr ∧ seq.Publishable tr ∧ m.Publishable tr) ∧ seqAt a b seq m tr.erase
    | .State_1111111111111 _ _ _ _ a b k s m seq =>
        ((sess a b k s tr ∧ seq.Publishable tr ∧ m.Publishable tr) ∧ seqAt a b seq m tr.erase) ∧ sentL a b m tr.erase
    | .State_1111121111 _ _ _ _ _ a b _ _ _ _ _ m seq | .State_11111211111 _ _ _ _ _ a b _ _ _ _ _ m seq
    | .State_111112111111 _ _ _ _ _ a b _ _ _ _ _ m seq => sentL a b m tr.erase ∧ seqAt a b seq m tr.erase
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono _ _ hle
    cases f
    all_goals first
      | trivial
      | exact sess_later hle h
      | exact ⟨sentL_later he h.1, seqAt_later he h.2⟩
      | exact ⟨sess_later hle h.1, pub_later' hle h.2⟩
      | exact ⟨⟨sess_later hle h.1.1, pub_later' hle h.1.2.1, pub_later' hle h.1.2.2⟩, seqAt_later he h.2⟩
      | exact ⟨⟨⟨sess_later hle h.1.1.1, pub_later' hle h.1.1.2.1, pub_later' hle h.1.1.2.2⟩, seqAt_later he h.1.2⟩,
          sentL_later he h.2⟩

/-- `Recv(a, b, m)`: `Sent(a, b, m)` was logged. -/
instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Recv a b m => sentL a b m tr.erase
    | _ => True

#tamarin_proof_invariant

#tamarin_proof_kit

/-! ## The rules keep the invariant -/

abbrev L0 (r : Rule Fact Action) : r.Vars → Nat → (Bytes → Label) × Usage :=
  fun _ _ => (fun _ => Label.pub, Usage.nothing)

/-- The labels of `p_1_`'s fresh values: `kEnc` (the fifth) is secret, the others public. -/
abbrev LK : p_1_.Vars → Nat → (Bytes → Label) × Usage :=
  fun _ i => if i = 4 then (fun _ => Label.secret, kEncUsage) else (fun _ => Label.pub, Usage.nothing)

set_option hygiene false in
/-- A rule that passes its state on: premise 0's invariant gives each conclusion's (or the
    conclusion's is trivial), and the rule has no actions with invariants and no outputs. -/
local macro "sapic_pass " r:ident : tactic => `(tactic| (
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [Tamarin.eventInv_mkInstance, $r:ident, Tamarin.ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [$r:ident]⟩⟩
  rule_concs $r
  all_goals first | trivial | exact FactInv.inv_later _ _ _ hle h))

theorem fresh_publishable {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact Label.canFlow_refl _ _⟩

theorem mid_ok : RuleInvF MessageIDRule (L0 _) := RuleInv.toF ⟨by rule_triv MessageIDRule⟩
theorem init_ok : RuleInvF Init (L0 _) := RuleInv.toF ⟨by rule_triv Init⟩
theorem a0_ok : RuleInvF A_0_111111 (L0 _) := RuleInv.toF ⟨by sapic_pass A_0_111111⟩
theorem pA_ok : RuleInvF p_1_1111111 (L0 _) := RuleInv.toF ⟨by sapic_pass p_1_1111111⟩
theorem lockab_ok : RuleInvF lockab_0_11111111 (L0 _) := RuleInv.toF ⟨by sapic_pass lockab_0_11111111⟩

theorem incseq_ok : RuleInvF incseq_0_111111111 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems _ (List.mem_cons_self ..)
  have h2 := hprems (Prem.linear (LFact.In ⟪pub "c", σ.«seq.1»⟫)) (by simp [incseq_0_111111111])
  simp only [Prem.fact, stateInv_In] at h2
  have hseq : σ.«seq.1».Publishable tr := tuple_args_publishable sig_known rfl h2 (by simp) _ (by simp)
  refine ⟨by simp [eventInv_mkInstance, incseq_0_111111111, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [incseq_0_111111111]⟩⟩
  rule_concs incseq_0_111111111
  exact ⟨sess_later hle h1, pub_later' hle hseq⟩⟩

theorem seqSent_ok : RuleInvF eventSeqSentabseq_0_1111111111 (L0 _) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ hprems
  have h1 : sess σ.«a.1» σ.«b.1» σ.«kEnc.1» σ.«kSign.1» tr ∧ σ.«seq.1».Publishable tr :=
    hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, eventSeqSentabseq_0_1111111111, ActInv.inv], fun tr' hle _ hlog =>
    ⟨?_, by simp [eventSeqSentabseq_0_1111111111]⟩⟩
  rule_concs eventSeqSentabseq_0_1111111111
  have h0 := hfr 0 (by decide)
  have e0 := (hfresh 0 (by decide)).2
  have hlen : tr.length - eventSeqSentabseq_0_1111111111.nFresh + 0 < tr.length :=
    freshAt_wellFormed (e0 ▸ Bytes.wellFormed_of_invariant _ _ h0.1)
  obtain ⟨hi, hl, -⟩ := lift3 hle h0
  have hm : fr[0].Publishable tr' := fresh_publishable hi hl
  have ha := actionAt_of_loggedAt hlog (a := Action.Seq_Sent σ.«a.1» σ.«b.1» σ.«seq.1») (List.mem_singleton.2 rfl)
  refine ⟨⟨sess_later hle h1.1, pub_later' hle h1.2, hm⟩, tr.length - eventSeqSentabseq_0_1111111111.nFresh + 0, e0, ?_⟩
  rw [show tr.length - eventSeqSentabseq_0_1111111111.nFresh + 0 + 1 = tr.length by
    simp only [eventSeqSentabseq_0_1111111111] at hlen ⊢; omega]
  exact ha⟩

/-- `event Sent(a, b, m)`: from now on, it is logged. -/
theorem sent_ok : RuleInvF eventSentabm_0_111111111111 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : (sess σ.«a.1» σ.«b.1» σ.«kEnc.1» σ.«kSign.1» tr ∧ σ.«seq.1».Publishable tr ∧ σ.«m.1».Publishable tr) ∧
      seqAt σ.«a.1» σ.«b.1» σ.«seq.1» σ.«m.1» tr.erase :=
    hprems _ (List.mem_cons_self ..)
  refine ⟨by simp [eventInv_mkInstance, eventSentabm_0_111111111111, ActInv.inv], fun tr' hle _ hlog =>
    ⟨?_, by simp [eventSentabm_0_111111111111]⟩⟩
  rule_concs eventSentabm_0_111111111111
  exact ⟨⟨⟨sess_later hle h1.1.1, pub_later' hle h1.1.2.1, pub_later' hle h1.1.2.2⟩,
    seqAt_later (Trace.erase.mono _ _ hle) h1.2⟩,
    actionAt_of_logged hlog (a := Action.Sent σ.«a.1» σ.«b.1» σ.«m.1») (List.mem_singleton.2 rfl)⟩⟩

/-- `A`'s message: an honest encryption under `kEnc`, as `Sent(a, b, m)` was logged. -/
theorem outr_ok : RuleInvF outrMHSHsencseqmpadmacMHSHseqmpadkSignkEnc_0_1111111111111 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h1 : ((sess σ.«a.1» σ.«b.1» σ.«kEnc.1» σ.«kSign.1» tr ∧ σ.«seq.1».Publishable tr ∧
      σ.«m.1».Publishable tr) ∧ seqAt σ.«a.1» σ.«b.1» σ.«seq.1» σ.«m.1» tr.erase) ∧
      sentL σ.«a.1» σ.«b.1» σ.«m.1» tr.erase :=
    hprems (Prem.linear (LFact.user (Fact.State_1111111111111 σ.prog_1 σ.prog_11111111 σ.prog_1111111111 σ.lock
      σ.«a.1» σ.«b.1» σ.«kEnc.1» σ.«kSign.1» σ.«m.1» σ.«seq.1»)))
      (by simp [outrMHSHsencseqmpadmacMHSHseqmpadkSignkEnc_0_1111111111111])
  simp only [outrMHSHsencseqmpadmacMHSHseqmpadkSignkEnc_0_1111111111111] at hwf
  refine ⟨by simp [eventInv_mkInstance, outrMHSHsencseqmpadmacMHSHseqmpadkSignkEnc_0_1111111111111, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · rule_concs outrMHSHsencseqmpadmacMHSHseqmpadkSignkEnc_0_1111111111111
    trivial
  · intro o ho
    simp only [outrMHSHsencseqmpadmacMHSHseqmpadkSignkEnc_0_1111111111111, List.mem_singleton] at ho
    subst ho
    obtain ⟨⟨⟨⟨⟨n, hkn, han, hbn⟩, hki, hkl, hku, hks⟩, hseq, hm⟩, hsq⟩, hsent⟩ := h1
    have hle' := Trace.erase.mono _ _ hle
    obtain ⟨hki', hkl', hku'⟩ := lift3 hle ⟨hki, hkl, hku⟩
    have hks' := pub_later' hle hks
    have hseq' := pub_later' hle hseq
    have hm' := pub_later' hle hm
    have hMH := isPub_publishable hwf.2.2.2.2.2.2.2.2.2.2.2.1 tr'
    have hSH := isPub_publishable hwf.2.2.2.2.2.2.2.2.2.2.2.2.1 tr'
    have hpad := isPub_publishable hwf.2.2.2.2.2.2.2.2.2.2.2.2.2 tr'
    have hmacm : ⟪σ.MH, σ.SH, σ.«seq.1», σ.«m.1», σ.pad⟫.Publishable tr' :=
      tuple_publishable sig_known rfl (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hMH, hSH, hseq', hm', hpad⟩)
    have hmac : mac(⟪σ.MH, σ.SH, σ.«seq.1», σ.«m.1», σ.pad⟫, σ.«kSign.1»).Publishable tr' := by
      rw [mac_node]
      exact node_publishable (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hmacm, hks'⟩)
    have hpt : ⟪σ.«seq.1», σ.«m.1», σ.pad, mac(⟪σ.MH, σ.SH, σ.«seq.1», σ.«m.1», σ.pad⟫, σ.«kSign.1»)⟫.Publishable tr' :=
      tuple_publishable sig_known rfl (by simp) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hseq', hm', hpad, hmac⟩)
    have hsenc : senc(⟪σ.«seq.1», σ.«m.1», σ.pad, mac(⟪σ.MH, σ.SH, σ.«seq.1», σ.«m.1», σ.pad⟫, σ.«kSign.1»)⟫,
        σ.«kEnc.1»).Publishable tr' := by
      rw [senc_node]
      refine senc_publishable hpt.1 hki' ?_
      rcases hku' with hu | hu
      · refine .inl ⟨publishable_canFlow hpt _, ?_⟩
        intro hu' n' hn'
        rw [hkn] at hn'
        obtain rfl := freshAt_inj hn'
        refine ⟨_, _, _, _, rfl, ?_⟩
        rw [← han, ← hbn]
        exact ⟨sentL_later hle' hsent, seqAt_later hle' hsq⟩
      · exact .inr ⟨hpt, hki', hu⟩
    exact tuple_publishable sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨hMH, hSH, hsenc⟩)⟩

theorem unlockab_ok : RuleInvF unlockab_0_11111111111111 (L0 _) := RuleInv.toF ⟨by rule_triv unlockab_0_11111111111111⟩

/-- `p_1_` starts a session: `prog`, `a`, `b`, `kSign`, `kEnc` are fresh values at consecutive
    positions, `kEnc` secret and the others public. -/
theorem p1_ok : RuleInvF p_1_ LK := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ _
  refine ⟨by simp [eventInv_mkInstance, p_1_, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [p_1_]⟩⟩
  have hk := lift3 hle (hfr 4 (by decide))
  have hs := lift3 hle (hfr 3 (by decide))
  have e4 := (hfresh 4 (by decide)).2
  have e1 := (hfresh 1 (by decide)).2
  have e2 := (hfresh 2 (by decide)).2
  simp only [LK, ↓reduceIte] at hk hs
  have hsess : sess fr[1] fr[2] fr[4] fr[3] tr' :=
    ⟨⟨tr.length - p_1_.nFresh + 4, e4, e1.trans (congrArg freshAt (by omega)),
      e2.trans (congrArg freshAt (by omega))⟩, hk.1, hk.2.1, hk.2.2, fresh_publishable hs.1 hs.2.1⟩
  rule_concs p_1_
  · exact hsess
  · exact hsess⟩

theorem b0_ok : RuleInvF B_0_111112 (L0 _) := RuleInv.toF ⟨by sapic_pass B_0_111112⟩
theorem pB_ok : RuleInvF p_1_1111121 (L0 _) := RuleInv.toF ⟨by sapic_pass p_1_1111121⟩
theorem lockba_ok : RuleInvF lockba_0_11111211 (L0 _) := RuleInv.toF ⟨by sapic_pass lockba_0_11111211⟩

/-- A secret label does not flow to `pub`. -/
theorem not_secret_pub {tr : ExecTrace} (h : Label.CanFlow Label.secret Label.pub tr) : False :=
  Label.not_isCorrupt_secret tr (corrupt_of_canFlow h)

/-- **`B` decrypts with its session's `kEnc`**, which is secret: the encryption is honest, so
    `Sent(a, b, m)` was logged, for `B`'s `a` and `b`. -/
theorem inr_ok : RuleInvF inrMHSHsencseqmpadxmackEnc_0_111112111 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 : sess σ.«a.1» σ.«b.1» σ.«kEnc.1» σ.«kSign.1» tr := hprems _ (List.mem_cons_self ..)
  have h2 := hprems (Prem.linear (LFact.In ⟪σ.«MH.1», σ.«SH.1»,
    senc(⟪σ.«seq.2», σ.«m.2», σ.«pad.1», σ.«xmac.1»⟫, σ.«kEnc.1»)⟫))
    (by simp [inrMHSHsencseqmpadxmackEnc_0_111112111])
  simp only [Prem.fact, stateInv_In] at h2
  have hsenc := tuple_args_publishable sig_known rfl h2 (by simp)
    (senc(⟪σ.«seq.2», σ.«m.2», σ.«pad.1», σ.«xmac.1»⟫, σ.«kEnc.1»)) (by simp)
  rw [senc_node] at hsenc
  obtain ⟨-, hok⟩ := senc_inv hsenc
  obtain ⟨⟨n, hkn, han, hbn⟩, -, hkl, hku, -⟩ := h1
  have hsent : sentL σ.«a.1» σ.«b.1» σ.«m.2» tr.erase ∧ seqAt σ.«a.1» σ.«b.1» σ.«seq.2» σ.«m.2» tr.erase := by
    rcases hok with ⟨-, hp⟩ | ⟨-, hkp⟩
    · rcases hku with hu | hu
      · rw [hu] at hp
        obtain ⟨seq, m, pad, mac, he, hs, hq⟩ := hp rfl n hkn
        have := tuple_inj sig_known rfl (by simp) he
        simp only [List.cons.injEq] at this
        rw [han, hbn, this.1, this.2.1]
        exact ⟨hs, hq⟩
      · exact (not_secret_pub (by rw [← hkl]; exact hu)).elim
    · exact (not_secret_pub (by rw [← hkl]; exact hkp.2)).elim
  refine ⟨by simp [eventInv_mkInstance, inrMHSHsencseqmpadxmackEnc_0_111112111, ActInv.inv], fun tr' hle _ _ =>
    ⟨?_, by simp [inrMHSHsencseqmpadxmackEnc_0_111112111]⟩⟩
  rule_concs inrMHSHsencseqmpadxmackEnc_0_111112111
  exact ⟨sentL_later (Trace.erase.mono _ _ hle) hsent.1, seqAt_later (Trace.erase.mono _ _ hle) hsent.2⟩⟩

theorem ifmac0_ok : RuleInvF ifxmacmacMHSHseqmpadkSign_0_1111121111 (L0 _) :=
  RuleInv.toF ⟨by sapic_pass ifxmacmacMHSHseqmpadkSign_0_1111121111⟩
theorem seqRecv_ok : RuleInvF eventSeqRecvabseq_0_11111211111 (L0 _) :=
  RuleInv.toF ⟨by sapic_pass eventSeqRecvabseq_0_11111211111⟩

/-- `event Recv(a, b, m)`: `Sent(a, b, m)` was logged. -/
theorem recv_ok : RuleInvF eventRecvabm_0_111112111111 (L0 _) := RuleInv.toF ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h : sentL σ.«a.1» σ.«b.1» σ.«m.2» tr.erase ∧ seqAt σ.«a.1» σ.«b.1» σ.«seq.2» σ.«m.2» tr.erase :=
    hprems _ (List.mem_cons_self ..)
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [eventRecvabm_0_111112111111]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [eventRecvabm_0_111112111111, List.mem_singleton] at ha
    subst ha
    exact h.1
  · rule_concs eventRecvabm_0_111112111111
    trivial⟩

theorem unlockba_ok : RuleInvF unlockba_0_1111121111111 (L0 _) := RuleInv.toF ⟨by rule_triv unlockba_0_1111121111111⟩
theorem ifmac1_ok : RuleInvF ifxmacmacMHSHseqmpadkSign_1_1111121111 (L0 _) :=
  RuleInv.toF ⟨by rule_triv ifxmacmacMHSHseqmpadkSign_1_1111121111⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, mid_ok⟩
  · exact ⟨_, init_ok⟩
  · exact ⟨_, a0_ok⟩
  · exact ⟨_, pA_ok⟩
  · exact ⟨_, lockab_ok⟩
  · exact ⟨_, incseq_ok⟩
  · exact ⟨_, seqSent_ok⟩
  · exact ⟨_, sent_ok⟩
  · exact ⟨_, outr_ok⟩
  · exact ⟨_, unlockab_ok⟩
  · exact ⟨_, p1_ok⟩
  · exact ⟨_, b0_ok⟩
  · exact ⟨_, pB_ok⟩
  · exact ⟨_, lockba_ok⟩
  · exact ⟨_, inr_ok⟩
  · exact ⟨_, ifmac0_ok⟩
  · exact ⟨_, seqRecv_ok⟩
  · exact ⟨_, recv_ok⟩
  · exact ⟨_, unlockba_ok⟩
  · exact ⟨_, ifmac1_ok⟩

/-! ## The lemma -/

/-- **`all_received_were_sent`**, proven with Bob DyLean's methodology. -/
theorem all_received_were_sent_proof : all_received_were_sent := by
  intro tr h _ _ A B m i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  obtain ⟨k, hk⟩ : sentL A B m (trP.prefix i).erase :=
    Trace.eventInv_of_eventLoggedAt ri i trP hinv hri _ hmem
  rw [Trace.erase_prefix] at hk
  obtain ⟨hlt, hk'⟩ := actionAt_prefix hk
  exact ⟨k, hk', hlt⟩

/-! ## `all_received_were_sent_injective` -/

set_option hygiene false in
/-- The steps of the theory's rules whose actions include the one in `hm`. -/
local macro "sapic_cases " h:ident hm:ident : tactic => `(tactic| (
  rcases mem_rules ($h).mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [MessageIDRule, Init, A_0_111111, p_1_1111111, lockab_0_11111111, incseq_0_111111111, eventSeqSentabseq_0_1111111111, eventSentabm_0_111111111111, outrMHSHsencseqmpadmacMHSHseqmpadkSignkEnc_0_1111111111111, unlockab_0_11111111111111, p_1_, B_0_111112, p_1_1111121, lockba_0_11111211, inrMHSHsencseqmpadxmackEnc_0_111112111, ifxmacmacMHSHseqmpadkSign_0_1111121111, eventSeqRecvabseq_0_11111211111, eventRecvabm_0_111112111111, unlockba_0_1111121111111, ifxmacmacMHSHseqmpadkSign_1_1111121111] at $hm:ident; done)))

set_option hygiene false in
/-- `sapic_back h => p σ hs h' hE hlt`: the step `h'` that stored the state fact that step `h`
    consumed (premise 0), the equalities `hE` of its terms with `h`'s, and its earlier event `hlt`. -/
local macro "sapic_back " h:ident " => " p:ident σ:ident hs:ident h2:ident hE:ident hlt:ident : tactic => `(tactic| (
  obtain ⟨_u, _hu, _hstu⟩ := Tamarin.SapicR.prem0_stored $h rfl
  first
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_Semistate_1 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_Semistate_1 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_Semistate_11111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_Semistate_11111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_Semistate_11111211 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_Semistate_11111211 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_11111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_1111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_111111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_1111111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111111111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_11111111111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111112 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_111112 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111211 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_11111211 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111112111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_111112111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111121111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_1111121111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_11111211111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_11111211111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_111112111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_111112111111 hes _hstu; have $hE : True := trivial)
    | obtain ⟨$p, $σ, $hs, $h2, rfl, $hE⟩ := origin_State_1111121111111 hes _hstu
    | (obtain ⟨$p, $σ, $hs, $h2, rfl⟩ := origin_State_1111121111111 hes _hstu; have $hE : True := trivial)
  have $hlt := Tamarin.SapicR.back_lt $h _hu
  clear _hu _hstu))


/-- **The receive chain of a `Recv(a, b, t)` at `i`**: the step `eventSeqRecv` before it logged
    `Seq_Recv(a, b, seq)`, and `t` is a fresh value `freshAt q` whose step logged `Seq_Sent(a, b, seq)`
    at `q + 1` (read off the stored invariant of the state fact that `eventSeqRecv` consumed); the
    `Recv` step consumed the state fact that `eventSeqRecv` stored. -/
theorem recv_chain {es : List (Entry Fact Action)} (hes : ReachableE rules es) {trP : ProofTrace}
    (htr : trP.erase = build es) (hinv : trP.Invariant) {a b t : Bytes} {i : Nat}
    (hi : ActionAt (build es) i (LAction.user (Action.Recv a b t))) :
    ∃ (pSR : List (Entry Fact Action)) (σSR : eventSeqRecvabseq_0_11111211111.Vars) (hsSR : List Nat) (seq : Bytes),
      StepAt rules es pSR eventSeqRecvabseq_0_11111211111 σSR hsSR ∧
      ActionAt (build es) (pSR.length + eventSeqRecvabseq_0_11111211111.nFresh)
        (LAction.user (Action.Seq_Recv a b seq)) ∧
      seqAt a b seq t (build es) ∧
      ∃ (pR : List (Entry Fact Action)) (σR : eventRecvabm_0_111112111111.Vars) (hsR : List Nat),
        StepAt rules es pR eventRecvabm_0_111112111111 σR hsR ∧ i = pR.length + eventRecvabm_0_111112111111.nFresh ∧
        (eventRecvabm_0_111112111111.instAt σR hsR pR.length).linear[0]? =
          some (pSR.length + eventSeqRecvabseq_0_11111211111.nFresh + 1 + 0) := by
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of trace_disjoint hes hi
  sapic_cases hst hm
  simp only [eventRecvabm_0_111112111111, List.mem_singleton, Action.Recv.injEq] at hm
  obtain ⟨rfl, rfl, rfl⟩ := hm
  obtain ⟨u, -, hstu, hlu⟩ := prem0_linear hst rfl
  obtain ⟨pSR, σSR, hsSR, hSR, rfl, eSR⟩ := origin_State_111112111111 hes hstu
  obtain ⟨u', -, hstu', -⟩ := prem0_linear hSR rfl
  have hat : (trP.erase.at? u' : Option (StE Fact)) = some ⟨LFact.user (Fact.State_11111211111 σSR.prog_1
      σSR.prog_11111211 σSR.prog_1111121111 σSR.«MH.1» σSR.«SH.1» σSR.«a.1» σSR.«b.1» σSR.«kEnc.1» σSR.«kSign.1»
      σSR.«lock.1» σSR.«pad.1» σSR.«xmac.1» σSR.«m.2» σSR.«seq.2»)⟩ := by
    rw [htr, at?_build_st (hd := trace_disjoint), hstu']; rfl
  obtain ⟨-, hsq⟩ := stored_inv hinv hat
  have hsq' := seqAt_later (Trace.erase.mono _ _ (Trace.prefix_le trP u')) hsq
  rw [htr] at hsq'
  have hact := act_of_step trace_disjoint hSR (a := Action.Seq_Recv σSR.«a.1» σSR.«b.1» σSR.«seq.2»)
    (by simp [eventSeqRecvabseq_0_11111211111])
  simp only [eSR] at hsq' hact
  exact ⟨pSR, σSR, hsSR, _, hSR, hact, hsq', p, σ, hs, hst, rfl, hlu⟩

/-- **`all_received_were_sent_injective`**: a message `t` is received once. Both receptions of `t`
    decrypted honest encryptions of `t`, whose sequence number and session are those of the one step
    that generated `t` (`seqAt`); so both logged `Seq_Recv(a, b, seq)`, which the restriction
    `B_Counter_No_Reuse` allows once, and the two `Recv` steps consumed the same state fact. -/
theorem all_received_were_sent_injective_proof : all_received_were_sent_injective := by
  intro tr h hlin hr A B t i hi
  obtain ⟨k, hk, hlt⟩ := all_received_were_sent_proof tr h hlin hr A B t i hi
  refine ⟨k, ⟨hk, hlt⟩, ?_⟩
  rintro ⟨A2, B2, i2, hi2, hne⟩
  obtain ⟨-, -, -, hnr, -⟩ := hr
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨trP, htrP, hinv⟩ := reachable_invariantF rules rules_ok _ h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨p1, σ1, hs1, seq1, h1, hSR1, ⟨q1, hq1, hss1⟩, pR1, σR1, hsR1, hR1, rfl, hl1⟩ := recv_chain hes htrP hinv hi
  obtain ⟨p2, σ2, hs2, seq2, h2, hSR2, ⟨q2, hq2, hss2⟩, pR2, σR2, hsR2, hR2, rfl, hl2⟩ := recv_chain hes htrP hinv hi2
  obtain rfl := freshAt_inj (hq1.symm.trans hq2)
  -- one `Seq_Sent` step at `q1 + 1`
  obtain ⟨pS, rS, σS, hsS, hS, hpos, hmS⟩ := step_of trace_disjoint hes hss1
  have hm2 := act_in_inst trace_disjoint hS (hpos ▸ hss2)
  sapic_cases hS hmS
  simp only [eventSeqSentabseq_0_1111111111, List.mem_singleton, Action.Seq_Sent.injEq] at hmS hm2
  obtain ⟨rfl, rfl, rfl⟩ := hmS
  obtain ⟨rfl, rfl, rfl⟩ := hm2
  -- one `Seq_Recv(a, b, seq)`, so one receive step
  have hj := hnr _ _ _ _ _ ⟨hSR1, hSR2⟩
  obtain ⟨-, hp⟩ := same_event rule_names_nodup h1 h2 hj
  rw [hp] at hl1
  have := consumed_once hl hR1 hR2 hl1 hl2
  exact hne this.symm

end OPC_UA_Secure_Communication
