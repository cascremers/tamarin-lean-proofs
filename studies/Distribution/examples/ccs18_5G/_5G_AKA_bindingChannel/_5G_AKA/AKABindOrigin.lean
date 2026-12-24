/-
  Design document §16: the uniqueness facts behind `injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev` and
  `injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev` of
  examples/ccs18-5G/5G-AKA-bindingChannel/5G_AKA.spthy (5G AKA with binding channels, CCS'18), from the origins
  of stored facts and events (`TamarinDyLean/Traces/Origin.lean`, the origin kit, D82), and the two lemmas' cores
  (with the invariant of `AKABindInv.lean`).

  The binding channel: the SEAF sends `air` on a fresh channel identifier `cid` and receives `aia` and `aca`
  on `cid`; an HSS session stores the `cid` of the `air` it received, and answers on it. Unless the SEAF's or
  the HSS's channels are compromised (then the attacker can inject, logging `Rev(_, 'secureChannel')`), the
  `aia` and the `aca` that the SEAF received come from HSS sessions that received the SEAF's one `air` on
  `cid` (fresh in the SEAF's step), which is one session (linear facts): the SUPI that the SEAF commits to is
  the subscriber of the key of its `K_seaf`. Also: one `Src` per `RAND` (the HSS's fresh value), one SEAF
  commit per `K_seaf` (`K_seaf` names `RAND`, so the HSS session, whose `aia` reaches one SEAF chain), and one
  UE key confirmation per `K_seaf` (`K_seaf` names the key and the sequence number, which the UE uses once,
  `sqn_ue_unique`).
-/
import Distribution.examples.ccs18_5G._5G_AKA_bindingChannel._5G_AKA.AKABindInv
import TamarinDyLean.Traces.Origin
import TamarinDyLean.Replay.Checks

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka».BB

-- origins of stored facts and their uniqueness (D82)
#tamarin_origin_kit

namespace Orig

set_option hygiene false in
/-- The steps behind an action `h ∈ r.actions …` of a step `hstep`: one goal per rule that logs it. -/
macro "bb_act_origin" h:ident : tactic => `(tactic|
  (rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_servNet, init_homeNet, add_subscription, reveal_Ltk_Sym, reveal_Ltk_Sqn, reveal_Ltk_supi, reveal_sk_HN, ue_sqn_increase, ue_send_attachReq, seaf_receive_attachReq_send_air, hss_receive_air_send_aia, seaf_receive_aia_send_authReq, ue_receive_authReq_freshness_success_send_authResp, ue_receive_authReq_fail_freshness_send_sync_failure, seaf_receive_authResp_send_ac, seaf_receive_syncFailure_send_authSync, hss_receive_ac_send_aca, seaf_receive_aca, hss_receive_authSync, ue_key_confirmation, seaf_key_confirmation_check] at $h:ident))

theorem node_eq' {f g : String} {a b : List Bytes} : node f a = node g b ↔ f = g ∧ a = b :=
  ⟨node_inj, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

theorem tup1 (x : Bytes) : tuple sig [x] = x := rfl

/-- Refute (or decompose) equations between tagged tuples. -/
macro "bb_tag_simp" h:ident : tactic => `(tactic|
  ((simp only [tuple_cons sig_known rfl, tup1, node_eq', List.cons.injEq, pub_eq_pub] at $h:ident) <;>
    (try simp at $h:ident)))

/-- The secure channel from the `SndS` at `u` to the `RcvS` at `w`: the `send_secure` step that consumes the
    `SndS`, and the `receive_secure` step that consumes its `Sec`. -/
def RcvChain (es : List (Entry Fact Action)) (u w : Nat) : Prop :=
  ∃ (p4 : List (Entry Fact Action)) (σ4 : send_secure.Vars) (p3 : List (Entry Fact Action))
    (σ3 : receive_secure.Vars),
    StepAt rules es p4 send_secure σ4 [u] ∧
    StepAt rules es p3 receive_secure σ3 [p4.length + send_secure.nFresh + 1 + 0] ∧
    w = p3.length + receive_secure.nFresh + 1 + 0

/-- The SEAF's steps from a received `aia` to its commit: the `seaf_receive_aia_send_authReq` step that consumes
    the `RcvS` at `w`, the `seaf_receive_authResp_send_ac` step that consumes its `St_2_SEAF`, and the
    `seaf_receive_aca` step at `i` that consumes that step's `St_3_SEAF`. -/
def AcaChain (es : List (Entry Fact Action)) (i w : Nat) : Prop :=
  ∃ (p2 : List (Entry Fact Action)) (σ2 : seaf_receive_aia_send_authReq.Vars) (u0 : Nat)
    (p1 : List (Entry Fact Action)) (σ1 : seaf_receive_authResp_send_ac.Vars) (v1 : Nat)
    (p0 : List (Entry Fact Action)) (σ0 : seaf_receive_aca.Vars) (x1 : Nat),
    StepAt rules es p2 seaf_receive_aia_send_authReq σ2 [u0, w] ∧
    StepAt rules es p1 seaf_receive_authResp_send_ac σ1
      [p2.length + seaf_receive_aia_send_authReq.nFresh + 1 + 0, v1] ∧
    StepAt rules es p0 seaf_receive_aca σ0 [p1.length + seaf_receive_authResp_send_ac.nFresh + 1 + 0, x1] ∧
    i = p0.length + seaf_receive_aca.nFresh

section Uniq

variable (hd : TraceDisjoint Fact Action) {es : List (Entry Fact Action)} (hes : ReachableE rules es)
  (hl : LinearE es)
include hd hes hl

/-- **One `Src` per `RAND`**: `Src(RAND, AUTN)` is logged by the HSS's step that generated `RAND`. -/
theorem src_unique {j1 j2 : Nat} {R AU1 AU2 : Bytes}
    (h1 : ActionAt (build es) j1 (.user (Action.Src R AU1)))
    (h2 : ActionAt (build es) j2 (.user (Action.Src R AU2))) : AU1 = AU2 := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es j1 _).1 h1
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  bb_act_origin hact
  obtain ⟨rfl, rfl⟩ := hact
  have hstep1 := hstep
  clear hstep
  obtain ⟨ri', hri', hmem'⟩ := (actionAt_build hd es j2 _).1 h2
  obtain ⟨pre', r', σ', hs', hstep, rfl, rfl, hact'⟩ := user_action_origin hes hri' hmem'
  bb_act_origin hact'
  obtain ⟨e1, rfl⟩ := hact'
  have hp := hss_receive_air_send_aia.unique_RAND hes hl hstep1 hstep e1
  have hi := hstep1.inst_eq hstep hp
  rw [← hi] at hmem'
  simp [Rule.instAt, mkInstance, hss_receive_air_send_aia] at hmem'
  exact hmem'.symm

/-- A channel from one `SndS` ends in one `RcvS`. -/
theorem rcv_down {u w w' : Nat} (h1 : RcvChain es u w) (h2 : RcvChain es u w') : w = w' := by
  obtain ⟨p4, σ4, p3, σ3, s4, s3, rfl⟩ := h1
  obtain ⟨q4, τ4, q3, τ3, t4, t3, rfl⟩ := h2
  have e4 := s4.same_of_linear hl t4 (k := 0) (u := u)
    (by simp [Rule.instAt, mkInstance, send_secure, Prem.isLinear])
    (by simp [Rule.instAt, mkInstance, send_secure, Prem.isLinear])
  have e3 := s3.same_of_linear hl t3 (k := 0) (u := p4.length + send_secure.nFresh + 1 + 0)
    (by simp [Rule.instAt, mkInstance, receive_secure, Prem.isLinear])
    (by rw [e4]; simp [Rule.instAt, mkInstance, receive_secure, Prem.isLinear])
  omega

/-- A `RcvS` is consumed by one SEAF chain. -/
theorem aca_down {i i2 w : Nat} (h1 : AcaChain es i w) (h2 : AcaChain es i2 w) : i = i2 := by
  obtain ⟨p2, σ2, u0, p1, σ1, v1, p0, σ0, x1, s2, s1, s0, rfl⟩ := h1
  obtain ⟨q2, τ2, u0', q1, τ1, v1', q0, τ0, x1', t2, t1, t0, rfl⟩ := h2
  have e2 := s2.same_of_linear hl t2 (k := 1) (u := w)
    (by simp [Rule.instAt, mkInstance, seaf_receive_aia_send_authReq, Prem.isLinear])
    (by simp [Rule.instAt, mkInstance, seaf_receive_aia_send_authReq, Prem.isLinear])
  have e1 := s1.same_of_linear hl t1 (k := 0) (u := p2.length + seaf_receive_aia_send_authReq.nFresh + 1 + 0)
    (by simp [Rule.instAt, mkInstance, seaf_receive_authResp_send_ac, Prem.isLinear])
    (by rw [e2]; simp [Rule.instAt, mkInstance, seaf_receive_authResp_send_ac, Prem.isLinear])
  have e0 := s0.same_of_linear hl t0 (k := 0) (u := p1.length + seaf_receive_authResp_send_ac.nFresh + 1 + 0)
    (by simp [Rule.instAt, mkInstance, seaf_receive_aca, Prem.isLinear])
    (by rw [e1]; simp [Rule.instAt, mkInstance, seaf_receive_aca, Prem.isLinear])
  omega

omit hd hl in
/-- **Where a received message comes from**: the `SndS` of an honest sender through the secure channel, or
    the attacker injected it (logging the compromise of the claimed sender's channels and `Injected`). -/
theorem rcv_origin {w : Nat} {cid A B m : Bytes}
    (hw : es[w]? = some (.st (.user (Fact.RcvS cid A B m)))) :
    (∃ u, RcvChain es u w ∧ es[u]? = some (.st (.user (Fact.SndS cid A B m)))) ∨
    (∃ (q : Nat) (ri : RuleInstance Action), es[q]? = some (.ev ri) ∧
      LAction.user (Action.Rev A (pub "secureChannel")) ∈ ri.actions ∧
      LAction.user (Action.Injected m) ∈ ri.actions) := by
  obtain ⟨p3, σ3, hs3, s3, rfl, e0, e1, e2, e3⟩ := origin_RcvS hes hw
  have hln3 : hs3.length = 1 := by have := s3.checks.1; simpa [receive_secure] using this
  match hs3, hln3, s3 with
  | [x0], _, s3 =>
    obtain ⟨-, hx⟩ := s3.prem _ (List.getElem_mem (n := 0) (by simp [receive_secure]))
    simp only [receive_secure, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hx
    rw [e0, e1, e2, e3] at hx
    rcases origin_Sec hes hx with ⟨p4, σ4, hs4, s4, rfl, f0, f1, f2, f3⟩ | ⟨p5, σ5, hs5, s5, rfl, f0, f1, f2, f3⟩
    · have hln4 : hs4.length = 1 := by have := s4.checks.1; simpa [send_secure] using this
      match hs4, hln4, s4 with
      | [y0], _, s4 =>
        obtain ⟨-, hy⟩ := s4.prem _ (List.getElem_mem (n := 0) (by simp [send_secure]))
        simp only [send_secure, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hy
        rw [f0, f1, f2, f3] at hy
        exact .inl ⟨y0, ⟨p4, σ4, p3, σ3, s4, s3, rfl⟩, hy⟩
    · right
      refine ⟨p5.length + secureChannel_compromised_in.nFresh, _, s5.event, ?_, ?_⟩
      · rw [← f1]; simp [Rule.instAt, mkInstance, secureChannel_compromised_in]
      · rw [← f3]; simp [Rule.instAt, mkInstance, secureChannel_compromised_in]

omit hd hl in
/-- **Where an `aia` that a SEAF received comes from**: the `SndS` of an HSS step, whose `K_seaf` it carries
    and whose channel identifier and parties it names, through the secure channel, or the attacker injected it. -/
theorem aia_origin {w : Nat} {cid A B R HX K AU : Bytes}
    (hw : es[w]? = some (.st (.user (Fact.RcvS cid A B ⟪pub "aia", ⟪R, HX, K, AU⟫⟫)))) :
    (∃ (p6 : List (Entry Fact Action)) (σ6 : hss_receive_air_send_aia.Vars) (hs6 : List Nat),
      StepAt rules es p6 hss_receive_air_send_aia σ6 hs6 ∧
      K = hss_receive_air_send_aia.K_seaf σ6 (freshVec p6.length hss_receive_air_send_aia.nFresh) ∧
      σ6.cid = cid ∧ σ6.idHN = A ∧ σ6.idSN = B ∧
      RcvChain es (p6.length + hss_receive_air_send_aia.nFresh + 1 + 2) w) ∨
    (∃ (q : Nat) (ri : RuleInstance Action), es[q]? = some (.ev ri) ∧
      LAction.user (Action.Rev A (pub "secureChannel")) ∈ ri.actions ∧
      LAction.user (Action.Injected ⟪pub "aia", ⟪R, HX, K, AU⟫⟫) ∈ ri.actions) := by
  rcases rcv_origin hes hw with ⟨u, hc, hu⟩ | h
  · rcases origin_SndS hes hu with ⟨p6, σ6, hs6, s6, rfl, e0, e1, e2, e⟩ | ⟨p6, σ6, hs6, s6, rfl, e0, e1, e2, e⟩ |
        ⟨p6, σ6, hs6, s6, rfl, e0, e1, e2, e⟩ | ⟨p6, σ6, hs6, s6, rfl, e0, e1, e2, e⟩ |
        ⟨p6, σ6, hs6, s6, rfl, e0, e1, e2, e⟩
    all_goals first
      | (exfalso; bb_tag_simp e; done)
      | (left
         refine ⟨p6, σ6, hs6, s6, ?_, e0, e1, e2, hc⟩
         bb_tag_simp e
         exact e.2.2.1.symm)
  · exact .inr h

omit hd hl in
/-- **Where an `aca` that a SEAF received comes from**: an HSS session (its `aia` step) with that channel
    identifier, parties and SUPI, or the attacker injected it. -/
theorem aca_origin {w : Nat} {cid A B s : Bytes}
    (hw : es[w]? = some (.st (.user (Fact.RcvS cid A B ⟪pub "aca", ⟪pub "confirm", s⟫⟫)))) :
    (∃ (p8 : List (Entry Fact Action)) (σ8 : hss_receive_air_send_aia.Vars) (hs8 : List Nat),
      StepAt rules es p8 hss_receive_air_send_aia σ8 hs8 ∧ σ8.cid = cid ∧ σ8.idHN = A ∧ σ8.idSN = B ∧
        σ8.supi = s) ∨
    (∃ (q : Nat) (ri : RuleInstance Action), es[q]? = some (.ev ri) ∧
      LAction.user (Action.Rev A (pub "secureChannel")) ∈ ri.actions) := by
  rcases rcv_origin hes hw with ⟨u, -, hu⟩ | ⟨q, ri, hq, hm, -⟩
  · rcases origin_SndS hes hu with ⟨p7, σ7, hs7, s7, rfl, e0, e1, e2, e⟩ | ⟨p7, σ7, hs7, s7, rfl, e0, e1, e2, e⟩ |
        ⟨p7, σ7, hs7, s7, rfl, e0, e1, e2, e⟩ | ⟨p7, σ7, hs7, s7, rfl, e0, e1, e2, e⟩ |
        ⟨p7, σ7, hs7, s7, rfl, e0, e1, e2, e⟩
    all_goals first
      | (exfalso; bb_tag_simp e; done)
      | skip
    bb_tag_simp e
    obtain ⟨u', -, hu'⟩ := hss_receive_ac_send_aca.premAt_0 s7
    obtain ⟨p8, σ8, hs8, s8, rfl, -, f1, f2, -, f4, -, -, -, -, -, -, -, f12⟩ := origin_St_1_HSS hes hu'
    left
    refine ⟨p8, σ8, hs8, s8, f12.trans e0, f1.trans e1, f4.trans e2, f2.trans ?_⟩
    exact e
  · exact .inr ⟨q, ri, hq, hm⟩

/-- **Two HSS sessions on one channel identifier, for one serving network, are one**, unless the serving
    network's channels are compromised: both received an `air` on `cid`, which only the SEAF's step that
    generated `cid` sends (or the attacker injects); its `SndS` reaches one `RcvS`. -/
theorem air_same {p6 p8 : List (Entry Fact Action)} {σ6 σ8 : hss_receive_air_send_aia.Vars} {hs6 hs8 : List Nat}
    (s6 : StepAt rules es p6 hss_receive_air_send_aia σ6 hs6) (s8 : StepAt rules es p8 hss_receive_air_send_aia σ8 hs8)
    (ec : σ6.cid = σ8.cid) (esn : σ6.idSN = σ8.idSN) (ehn : σ6.idHN = σ8.idHN) :
    (∃ (q : Nat) (ri : RuleInstance Action), es[q]? = some (.ev ri) ∧
      LAction.user (Action.Rev σ6.idSN (pub "secureChannel")) ∈ ri.actions) ∨ p6.length = p8.length := by
  have hln6 : hs6.length = 5 := by have := s6.checks.1; simpa [hss_receive_air_send_aia] using this
  have hln8 : hs8.length = 5 := by have := s8.checks.1; simpa [hss_receive_air_send_aia] using this
  match hs6, hln6, s6, hs8, hln8, s8 with
  | [a0, a1, a2, a3, a4], _, s6, [b0, b1, b2, b3, b4], _, s8 =>
    obtain ⟨-, ha⟩ := s6.prem _ (List.getElem_mem (n := 1) (by simp [hss_receive_air_send_aia]))
    obtain ⟨-, hb⟩ := s8.prem _ (List.getElem_mem (n := 1) (by simp [hss_receive_air_send_aia]))
    simp only [hss_receive_air_send_aia, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      List.getElem_cons_succ, Prem.fact] at ha hb
    rcases rcv_origin hes ha with ⟨u6, c6, hu6⟩ | ⟨q, ri, hq, hm, -⟩
    · rcases rcv_origin hes hb with ⟨u8, c8, hu8⟩ | ⟨q, ri, hq, hm, -⟩
      · -- both `air` from the SEAF's step that generated `cid`
        have src : ∀ {u : Nat} {c A B m : Bytes}, es[u]? = some (.st (.user (Fact.SndS c A B ⟪pub "air", m⟫))) →
            ∃ (p9 : List (Entry Fact Action)) (σ9 : seaf_receive_attachReq_send_air.Vars) (hs9 : List Nat),
              StepAt rules es p9 seaf_receive_attachReq_send_air σ9 hs9 ∧
              u = p9.length + seaf_receive_attachReq_send_air.nFresh + 1 + 1 ∧
              seaf_receive_attachReq_send_air.cid (freshVec p9.length seaf_receive_attachReq_send_air.nFresh) = c := by
          intro u c A B m hu
          rcases origin_SndS hes hu with ⟨p9, σ9, hs9, s9, rfl, e0, -, -, -⟩ | ⟨p9, σ9, hs9, s9, rfl, -, -, -, e⟩ |
              ⟨p9, σ9, hs9, s9, rfl, -, -, -, e⟩ | ⟨p9, σ9, hs9, s9, rfl, -, -, -, e⟩ |
              ⟨p9, σ9, hs9, s9, rfl, -, -, -, e⟩
          · exact ⟨p9, σ9, hs9, s9, rfl, e0⟩
          all_goals (exfalso; bb_tag_simp e)
        obtain ⟨p9, σ9, hs9, s9, rfl, e9⟩ := src hu6
        obtain ⟨p9', σ9', hs9', s9', hu8', e9'⟩ := src hu8
        have hp := seaf_receive_attachReq_send_air.unique_cid hes hl s9 s9' (e9.trans (ec.trans e9'.symm))
        rw [← hp] at hu8'
        subst hu8'
        have hw := rcv_down hd hes hl c6 c8
        subst hw
        right
        exact s6.same_of_linear hl s8 (k := 0) (u := a1)
          (by simp [Rule.instAt, mkInstance, hss_receive_air_send_aia, Prem.isLinear])
          (by simp [Rule.instAt, mkInstance, hss_receive_air_send_aia, Prem.isLinear])
      · left
        exact ⟨q, ri, hq, by rw [esn]; exact hm⟩
    · exact .inl ⟨q, ri, hq, hm⟩

/-- **The binding channel**: the `K_seaf` that the SEAF of a `seaf_receive_aca` step received was injected
    (`idHN`'s channels compromised), or it is an HSS session's (for that serving network and home network,
    whose key is a subscription's), and the SUPI that the step received in `aca` is that session's SUPI, unless
    the channels of `idHN` or `idSN` are compromised. -/
theorem aca_bind {pre0 : List (Entry Fact Action)} {σ0 : seaf_receive_aca.Vars} {hs0 : List Nat}
    (hstep : StepAt rules es pre0 seaf_receive_aca σ0 hs0) :
    (∃ (q : Nat) (ri : RuleInstance Action) (R HX AU : Bytes), es[q]? = some (.ev ri) ∧
      LAction.user (Action.Rev σ0.idHN (pub "secureChannel")) ∈ ri.actions ∧
      LAction.user (Action.Injected ⟪pub "aia", ⟪R, HX, σ0.K_seaf, AU⟫⟫) ∈ ri.actions) ∨
    ∃ (p6 : List (Entry Fact Action)) (σ6 : hss_receive_air_send_aia.Vars) (hs6 : List Nat),
      StepAt rules es p6 hss_receive_air_send_aia σ6 hs6 ∧
      σ0.K_seaf = hss_receive_air_send_aia.K_seaf σ6 (freshVec p6.length hss_receive_air_send_aia.nFresh) ∧
      σ6.idHN = σ0.idHN ∧ σ6.idSN = σ0.idSN ∧
      (∃ u : Nat, es[u]? = some (Entry.st (LFact.user (Fact.Ltk_Sym σ6.supi σ6.idHN σ6.k σ6.sqn_root)))) ∧
      ((∃ (q : Nat) (ri : RuleInstance Action), es[q]? = some (.ev ri) ∧
          LAction.user (Action.Rev σ0.idHN (pub "secureChannel")) ∈ ri.actions) ∨
        (∃ (q : Nat) (ri : RuleInstance Action), es[q]? = some (.ev ri) ∧
          LAction.user (Action.Rev σ0.idSN (pub "secureChannel")) ∈ ri.actions) ∨
        σ6.supi = σ0.supi) := by
  have hln : hs0.length = 2 := by have := hstep.checks.1; simpa [seaf_receive_aca] using this
  match hs0, hln, hstep with
  | [x0, x1], _, h0 =>
    obtain ⟨-, hu⟩ := h0.prem _ (List.getElem_mem (n := 0) (by simp [seaf_receive_aca]))
    obtain ⟨-, hv⟩ := h0.prem _ (List.getElem_mem (n := 1) (by simp [seaf_receive_aca]))
    simp only [seaf_receive_aca, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      List.getElem_cons_succ, Prem.fact] at hu hv
    obtain ⟨p1, σ1, hs1, s1, rfl, -, e1, -, -, e4, -, -, e7, e8⟩ := origin_St_3_SEAF hes hu
    have hln1 : hs1.length = 2 := by have := s1.checks.1; simpa [seaf_receive_authResp_send_ac] using this
    match hs1, hln1, s1 with
    | [y0, y1], _, s1 =>
      obtain ⟨-, hy⟩ := s1.prem _ (List.getElem_mem (n := 0) (by simp [seaf_receive_authResp_send_ac]))
      simp only [seaf_receive_authResp_send_ac, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        Prem.fact] at hy
      obtain ⟨p2, σ2, hs2, s2, rfl, -, f1, -, -, f4, -, -, f7, f8⟩ := origin_St_2_SEAF hes hy
      have hln2 : hs2.length = 2 := by have := s2.checks.1; simpa [seaf_receive_aia_send_authReq] using this
      match hs2, hln2, s2 with
      | [z0, z1], _, s2 =>
        obtain ⟨-, hz⟩ := s2.prem _ (List.getElem_mem (n := 1) (by simp [seaf_receive_aia_send_authReq]))
        simp only [seaf_receive_aia_send_authReq, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
          List.getElem_cons_succ, Prem.fact] at hz
        have eHN : σ2.idHN = σ0.idHN := f4.trans e4
        have eSN : σ2.idSN = σ0.idSN := f1.trans e1
        have eK : σ2.K_seaf = σ0.K_seaf := f7.trans e7
        have eC : σ2.cid = σ0.cid := f8.trans e8
        rcases aia_origin hes hz with ⟨p6, σ6, hs6, s6, hK6, c6, hn6, sn6, -⟩ | ⟨q, ri, hq, hm1, hm2⟩
        · right
          obtain ⟨u, -, hu6⟩ := hss_receive_air_send_aia.premAt_2 s6
          refine ⟨p6, σ6, hs6, s6, eK ▸ hK6, hn6.trans eHN, sn6.trans eSN, ⟨u, hu6⟩, ?_⟩
          rcases aca_origin hes hv with ⟨p8, σ8, hs8, s8, c8, hn8, sn8, su8⟩ | ⟨q, ri, hq, hm⟩
          · rcases air_same hd hes hl s6 s8 ((c6.trans eC).trans c8.symm) ((sn6.trans eSN).trans sn8.symm)
                ((hn6.trans eHN).trans hn8.symm) with ⟨q, ri, hq, hm⟩ | hp
            · exact .inr (.inl ⟨q, ri, hq, by rw [← sn6.trans eSN]; exact hm⟩)
            · have hc := s6.conc_eq s8 hp 0 (by simp [hss_receive_air_send_aia]) (by simp [hss_receive_air_send_aia])
              simp only [hss_receive_air_send_aia, List.getElem_cons_zero, Fact.St_1_HSS.injEq] at hc
              exact .inr (.inr (hc.2.2.1.trans su8))
          · exact .inl ⟨q, ri, hq, hm⟩
        · left
          refine ⟨q, ri, σ2.RAND, σ2.HXRES_star, σ2.AUTN, hq, by rw [← eHN]; exact hm1, ?_⟩
          rw [← eK]; exact hm2

/-- **The SEAF's commit on `K_seaf` with the UE**, back to the `aia` it received: its chain consumed a `RcvS`
    of an `aia` with that `K_seaf`. -/
theorem aca_up {i : Nat} {a b t : Bytes}
    (h1 : ActionAt (build es) i (.user (Action.Commit a b ⟪pub "SEAF", pub "UE", ⟪pub "K_seaf", t⟫⟫))) :
    ∃ w cid A B R HX AU, AcaChain es i w ∧
      es[w]? = some (.st (.user (Fact.RcvS cid A B ⟪pub "aia", ⟪R, HX, t, AU⟫⟫))) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 h1
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  bb_act_origin hact <;> bb_tag_simp hact
  obtain ⟨-, -, rfl⟩ := hact
  have hln : hs.length = 2 := by have := hstep.checks.1; simpa [seaf_receive_aca] using this
  match hs, hln, hstep with
  | [x0, x1], _, h0 =>
    obtain ⟨-, hu⟩ := h0.prem _ (List.getElem_mem (n := 0) (by simp [seaf_receive_aca]))
    simp only [seaf_receive_aca, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu
    obtain ⟨p1, σ1, hs1, s1, rfl, -, -, -, -, -, -, -, eK1, -⟩ := origin_St_3_SEAF hes hu
    have hln1 : hs1.length = 2 := by have := s1.checks.1; simpa [seaf_receive_authResp_send_ac] using this
    match hs1, hln1, s1 with
    | [y0, y1], _, s1 =>
      obtain ⟨-, hv⟩ := s1.prem _ (List.getElem_mem (n := 0) (by simp [seaf_receive_authResp_send_ac]))
      simp only [seaf_receive_authResp_send_ac, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        Prem.fact] at hv
      obtain ⟨p2, σ2, hs2, s2, rfl, -, -, -, -, -, -, -, eK2, -⟩ := origin_St_2_SEAF hes hv
      have hln2 : hs2.length = 2 := by have := s2.checks.1; simpa [seaf_receive_aia_send_authReq] using this
      match hs2, hln2, s2 with
      | [z0, z1], _, s2 =>
        obtain ⟨-, hw⟩ := s2.prem _ (List.getElem_mem (n := 1) (by simp [seaf_receive_aia_send_authReq]))
        simp only [seaf_receive_aia_send_authReq, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
          List.getElem_cons_succ, Prem.fact] at hw
        refine ⟨z1, σ2.cid, σ2.idHN, σ2.idSN, σ2.RAND, σ2.HXRES_star, σ2.AUTN,
          ⟨p2, σ2, z0, p1, σ1, y1, pre, σ, x1, s2, s1, h0, rfl⟩, ?_⟩
        rw [hw, ← eK1, ← eK2]

/-- **The SEAF's commits on one `K_seaf` with the UE are one step**, or the attacker injected an `aia` with
    that `K_seaf`: both chains come from HSS steps with the `RAND` of `K_seaf`, which is one step, whose
    `SndS` reaches one `RcvS` and one commit. -/
theorem seaf_kseaf_unique {i i2 : Nat} {a b a2 b2 t : Bytes}
    (h1 : ActionAt (build es) i (.user (Action.Commit a b ⟪pub "SEAF", pub "UE", ⟪pub "K_seaf", t⟫⟫)))
    (h2 : ActionAt (build es) i2 (.user (Action.Commit a2 b2 ⟪pub "SEAF", pub "UE", ⟪pub "K_seaf", t⟫⟫))) :
    i = i2 ∨ ∃ (q : Nat) (ri : RuleInstance Action) (A R HX AU : Bytes), es[q]? = some (.ev ri) ∧
      LAction.user (Action.Rev A (pub "secureChannel")) ∈ ri.actions ∧
      LAction.user (Action.Injected ⟪pub "aia", ⟪R, HX, t, AU⟫⟫) ∈ ri.actions := by
  obtain ⟨w1, c1, A1, B1, R1, HX1, AU1, ch1, hw1⟩ := aca_up hd hes hl h1
  obtain ⟨w2, c2, A2, B2, R2, HX2, AU2, ch2, hw2⟩ := aca_up hd hes hl h2
  rcases aia_origin hes hw1 with ⟨p6, σ6, hs6, s6, et1, -, -, -, r1⟩ | ⟨q, ri, hq, hm, hm'⟩
  · rcases aia_origin hes hw2 with ⟨p7, σ7, hs7, s7, et2, -, -, -, r2⟩ | ⟨q, ri, hq, hm, hm'⟩
    · have e : kseafF σ6.k (hss_receive_air_send_aia.RAND (freshVec p6.length hss_receive_air_send_aia.nFresh))
            σ6.idSN (union(σ6.SqnHSS, pub "1")) =
          kseafF σ7.k (hss_receive_air_send_aia.RAND (freshVec p7.length hss_receive_air_send_aia.nFresh))
            σ7.idSN (union(σ7.SqnHSS, pub "1")) :=
        et1.symm.trans et2
      obtain ⟨-, eR, -, -⟩ := kseafF_inj e
      have hp := hss_receive_air_send_aia.unique_RAND hes hl s6 s7 eR
      rw [hp] at r1
      exact .inl (aca_down hd hes hl ch1 (rcv_down hd hes hl r1 r2 ▸ ch2))
    · exact .inr ⟨q, ri, A2, R2, HX2, AU2, hq, hm, hm'⟩
  · exact .inr ⟨q, ri, A1, R1, HX1, AU1, hq, hm, hm'⟩

end Uniq

end Orig

/-! ## From the invariant and the origins to the lemmas -/

section Final

variable {trP : ProofTrace} (hinv : trP.Invariant)
include hinv

omit hinv in
/-- An action logged in a prefix of the trace is logged in the trace. -/
theorem act_full {i j : Nat} {a : LAction Action} (h : ActionAt (trP.prefix i).erase j a) : ActionAt trP.erase j a := by
  rw [Trace.erase_prefix] at h; exact (actionAt_prefix h).2

omit hinv in
/-- An action logged in a prefix of the trace is logged before its end. -/
theorem act_lt {i j : Nat} {a : LAction Action} (h : ActionAt (trP.prefix i).erase j a) : j < i := by
  rw [Trace.erase_prefix] at h; exact (actionAt_prefix h).1

/-- The invariant of a stored fact, on the trace. -/
theorem stored_es {es : List (Entry Fact Action)} (hes : trP.erase = build es) {k : Nat} {f : Fact}
    (hk : es[k]? = some (.st (.user f))) : FactInv.inv f trP := by
  have h := stored_inv hinv (i := k) (f := LFact.user f) (by rw [hes, at?_build_st trace_disjoint es k, hk]; rfl)
  exact FactInv.inv_later f _ _ (Trace.prefix_le trP k) h

omit hinv in
/-- A value publishable on a prefix of the trace has a corrupt label on the trace. -/
theorem corrupt_of_pub {q : Nat} {x : Bytes} (h : x.Publishable (trP.prefix q)) :
    (x.label trP).IsCorrupt trP.erase := by
  have hc := corrupt_of_canFlow (Label.CanFlow.mono _ _ _ _ (Trace.erase.mono _ _ (Trace.prefix_le trP q)) h.2)
  rwa [label_trP (Bytes.wellFormed_of_invariant _ _ h.1)] at hc

/-- An `aia` injected with `K` makes `K` publishable then. -/
theorem injected_key {q : Nat} {R HX K AU : Bytes}
    (h : ActionAt trP.erase q (LAction.user (Action.Injected ⟪pub "aia", ⟪R, HX, K, AU⟫⟫))) :
    (K.label trP).IsCorrupt trP.erase := by
  obtain ⟨_, -, -, hpub0⟩ := act_inv hinv h
  have hpub : (⟪pub "aia", ⟪R, HX, K, AU⟫⟫ : Bytes).Publishable (trP.prefix q) := hpub0
  exact corrupt_of_pub (quad_args_pub (pair_args_pub hpub).2).2.2.1

/-- **One UE key confirmation per `K_seaf`**: `K_seaf` names the key (so the subscription) and the sequence
    number that the UE's step used (`sqn_ue_unique`), whose `St_2_UE` one confirmation consumes. -/
theorem ue_conf_unique (hd : TraceDisjoint Fact Action) {es : List (Entry Fact Action)} (hes : ReachableE rules es)
    (hl : LinearE es) (hes_eq : trP.erase = build es)
    (huniq : ∀ (supi HN Sqn : Bytes) (i j : Nat), ActionAt (build es) i (.user (Action.Sqn_UE_Use supi HN Sqn)) ∧
      ActionAt (build es) j (.user (Action.Sqn_UE_Use supi HN Sqn)) → i = j)
    {i i2 : Nat} {a b a2 b2 t : Bytes}
    (h1 : ActionAt (build es) i (.user (Action.CommitConf a b ⟪pub "UE", pub "SEAF", ⟪pub "K_seaf", t⟫⟫)))
    (h2 : ActionAt (build es) i2 (.user (Action.CommitConf a2 b2 ⟪pub "UE", pub "SEAF", ⟪pub "K_seaf", t⟫⟫))) :
    i = i2 := by
  -- the UE step behind a confirmation: its `St_2_UE`, the step that stored it, and its subscription
  have up : ∀ {i : Nat} {a b : Bytes},
      ActionAt (build es) i (.user (Action.CommitConf a b ⟪pub "UE", pub "SEAF", ⟪pub "K_seaf", t⟫⟫)) →
      ∃ (pre : List (Entry Fact Action)) (σ : ue_key_confirmation.Vars) (x0 x1 : Nat)
        (pρ : List (Entry Fact Action)) (ρ : ue_receive_authReq_freshness_success_send_authResp.Vars)
        (hsρ : List Nat),
        StepAt rules es pre ue_key_confirmation σ [x0, x1] ∧ i = pre.length + ue_key_confirmation.nFresh ∧
        StepAt rules es pρ ue_receive_authReq_freshness_success_send_authResp ρ hsρ ∧
        x0 = pρ.length + ue_receive_authReq_freshness_success_send_authResp.nFresh + 1 + 0 ∧
        t = kseafF ρ.k ρ.RAND ρ.idSN (union(ρ.SqnUE, ρ.dif)) ∧
        subRel ρ.supi ρ.idHN ρ.k ρ.sqn_root trP.erase := by
    intro i a b h
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 h
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    bb_act_origin hact <;> bb_tag_simp hact
    obtain ⟨-, -, rfl⟩ := hact
    have hln : hs.length = 2 := by have := hstep.checks.1; simpa [ue_key_confirmation] using this
    match hs, hln, hstep with
    | [x0, x1], _, h0 =>
      obtain ⟨-, hu⟩ := h0.prem _ (List.getElem_mem (n := 0) (by simp [ue_key_confirmation]))
      simp only [ue_key_confirmation, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu
      obtain ⟨pρ, ρ, hsρ, sρ, rfl, -, -, -, -, -, -, eK⟩ := origin_St_2_UE hes hu
      obtain ⟨u, -, hu1⟩ := ue_receive_authReq_freshness_success_send_authResp.premAt_0 sρ
      have hltk : ltkOk ρ.supi ρ.idHN ρ.k ρ.sqn_root trP := stored_es hinv hes_eq hu1
      exact ⟨pre, σ, _, x1, pρ, ρ, hsρ, h0, rfl, sρ, rfl, eK.symm, hltk.1⟩
  obtain ⟨pre, σ, x0, x1, pρ, ρ, hsρ, s0, rfl, sρ, rfl, et, hsub⟩ := up h1
  obtain ⟨pre', σ', x0', x1', pρ', ρ', hsρ', s0', rfl, sρ', rfl, et', hsub'⟩ := up h2
  have hn := sρ.wf
  have hn' := sρ'.wf
  simp only [ue_receive_authReq_freshness_success_send_authResp] at hn hn'
  obtain ⟨-, -, -, -, -, hn1, -, -, hn2, -⟩ := hn
  obtain ⟨-, -, -, -, -, hn1', -, -, hn2', -⟩ := hn'
  obtain ⟨ek, -, -, eS⟩ := kseafF_inj' (union_node hn1 hn2) (union_node hn1' hn2') (et.symm.trans et')
  rw [← ek] at hsub'
  obtain ⟨es1, es2⟩ := subRel_unique hinv hsub hsub'
  have use : ∀ {pρ : List (Entry Fact Action)} {ρ : ue_receive_authReq_freshness_success_send_authResp.Vars}
      {hsρ : List Nat}, StepAt rules es pρ ue_receive_authReq_freshness_success_send_authResp ρ hsρ →
      ActionAt (build es) (pρ.length + ue_receive_authReq_freshness_success_send_authResp.nFresh)
        (.user (Action.Sqn_UE_Use ρ.supi ρ.idHN (union(ρ.SqnUE, ρ.dif)))) := by
    intro pρ ρ hsρ s
    exact (actionAt_build hd es _ _).2 ⟨_, s.event, by
      simp [Rule.instAt, mkInstance, ue_receive_authReq_freshness_success_send_authResp]⟩
  have hu1 := use sρ
  have hu2 := use sρ'
  rw [← es1, ← es2, ← eS] at hu2
  have hp := huniq _ _ _ _ _ ⟨hu1, hu2⟩
  have hp' : pρ.length = pρ'.length := by omega
  have := s0.same_of_linear hl s0' (k := 0) (u := pρ.length + ue_receive_authReq_freshness_success_send_authResp.nFresh + 1 + 0)
    (by simp [Rule.instAt, mkInstance, ue_key_confirmation, Prem.isLinear])
    (by rw [hp']; simp [Rule.instAt, mkInstance, ue_key_confirmation, Prem.isLinear])
  omega

end Final

/-- **`injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev`**: the SEAF's `K_seaf` is an HSS session's, whose
    `RES_star` the SEAF received, so a UE of the session's key ran on the `K_seaf` of the counter of the MAC it
    checked (`commitOk`), which is the session's (one `Src` per `RAND`); the SUPI that the SEAF commits to is
    the session's (the binding channel, `Orig.aca_bind`), so that UE's; one SEAF commit per `K_seaf`
    (`Orig.seaf_kseaf_unique`; an injected `aia` makes `K_seaf` known: `kseaf_known`). -/
theorem L1_core : injectiveagreement_seaf_ue_kseaf_noKeyRev_noChanRev := by
  intro tr h hlin _ a b t i hi
  have hd : TraceDisjoint Fact Action := trace_disjoint
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable hd h
  have hl : LinearE es := (linear_build hd es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  have toB : ∀ {q : Nat} {x : LAction Action}, ActionAt trP.erase q x → ActionAt (build es) q x := by
    intro q x hx; rw [← hes_eq]; exact hx
  have ofE : ∀ {q : Nat} {ri : RuleInstance Action} {x : LAction Action}, es[q]? = some (.ev ri) →
      x ∈ ri.actions → ActionAt trP.erase q x := by
    intro q ri x hq hm; rw [hes_eq]; exact (actionAt_build hd es q _).2 ⟨ri, hq, hm⟩
  obtain ⟨ri, hri, -, hinvc⟩ := act_inv hinv hi
  have hok : commitOk a ⟪pub "SEAF", pub "UE", ⟪pub "K_seaf", t⟫⟫ ri.actions (trP.prefix i).erase := hinvc
  -- the commit's step
  obtain ⟨ri0, hri0, hmem0⟩ := (actionAt_build hd es i _).1 (toB hi)
  obtain ⟨pre0, r0, σ0, hs0, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri0 hmem0
  bb_act_origin hact <;> bb_tag_simp hact
  obtain ⟨rfl, rfl, rfl⟩ := hact
  have hHN := ofE (x := LAction.user (Action.Honest σ0.idHN)) hri0 (by simp [Rule.instAt, mkInstance, seaf_receive_aca])
  have hSN := ofE (x := LAction.user (Action.Honest σ0.idSN)) hri0 (by simp [Rule.instAt, mkInstance, seaf_receive_aca])
  have hSU := ofE (x := LAction.user (Action.Honest σ0.supi)) hri0 (by simp [Rule.instAt, mkInstance, seaf_receive_aca])
  rcases hok σ0.K_seaf rfl with ⟨X, ⟨r, hr⟩, hX⟩ | ⟨X, key, r, hr, hX⟩ |
      ⟨k, R, Sq, S, supiU, idHNU, sqnU, j, eK, hsrcq, hsubU, hj, hsrcS⟩
  · exact .inr (.inr ⟨X, r, act_full hr, ri, hri, hX⟩)
  · exact .inr (.inl ⟨X, key, r, act_full hr, ri, hri, hX⟩)
  rcases Orig.aca_bind hd hes hl hstep with ⟨q, rq, R', HX', AU', hq, hm, -⟩ |
      ⟨p6, σ6, hs6, s6, eK6, hn6, sn6, ⟨u, hu⟩, hcase⟩
  · exact .inr (.inr ⟨σ0.idHN, q, ofE hq hm, hHN⟩)
  -- the HSS session: its key is the commit clause's, its SUPI the UE's
  have hltk : ltkOk σ6.supi σ6.idHN σ6.k σ6.sqn_root trP := stored_es hinv hes_eq hu
  have e6 : kseafF σ6.k (hss_receive_air_send_aia.RAND (freshVec p6.length hss_receive_air_send_aia.nFresh))
      σ6.idSN (union(σ6.SqnHSS, pub "1")) = kseafF k R σ0.idSN Sq := eK6.symm.trans eK
  obtain ⟨rfl, -, -, -⟩ := kseafF_inj e6
  obtain ⟨esu, -⟩ := subRel_unique hinv hltk.1 (subRel_prefix hsubU)
  have hnS6 : IsNormal sig σ6.SqnHSS := by
    have hw := s6.wf
    simp only [hss_receive_air_send_aia] at hw
    exact hw.2.2.2.2.2.2.2.2.1
  have huN6 : uN (union(σ6.SqnHSS, pub "1")) := union_node hnS6 (.pub _ (isPub_pub _))
  -- a known `K_seaf`: a channel compromise of the serving network, or a key reveal by the home network
  have secret : (σ0.K_seaf.label trP).IsCorrupt trP.erase →
      (∃ X key r, ActionAt trP.erase r (LAction.user (Action.Rev X ⟪pub "k", key⟫)) ∧
        ActionAt trP.erase (pre0.length + seaf_receive_aca.nFresh) (LAction.user (Action.Honest X))) ∨
      ∃ X r, ActionAt trP.erase r (LAction.user (Action.Rev X (pub "secureChannel"))) ∧
        ActionAt trP.erase (pre0.length + seaf_receive_aca.nFresh) (LAction.user (Action.Honest X)) := by
    intro hc
    rw [eK6] at hc
    rcases kseaf_known hinv hltk.1 hltk.2.1 huN6 hc with ⟨r, hr⟩ | ⟨r, -, hr⟩
    · exact .inr ⟨σ0.idSN, r, by rw [← sn6]; exact hr, hSN⟩
    · exact .inl ⟨σ0.idHN, _, r, by rw [← hn6]; exact hr, hHN⟩
  rcases hcase with ⟨q, rq, hq, hm⟩ | ⟨q, rq, hq, hm⟩ | hsupi
  · exact .inr (.inr ⟨σ0.idHN, q, ofE hq hm, hHN⟩)
  · exact .inr (.inr ⟨σ0.idSN, q, ofE hq hm, hSN⟩)
  have esU : supiU = σ0.supi := esu.symm.trans hsupi
  subst esU
  rcases hsrcS with ⟨j1, hj1⟩ | ⟨j', hj'⟩
  · obtain ⟨j2, hj2⟩ := hsrcq
    have hAU := Orig.src_unique hd hes hl (toB (act_full hj1)) (toB (act_full hj2))
    obtain rfl : S = Sq := autn_inj hAU
    have hrun : ActionAt trP.erase j (LAction.user (Action.Running σ0.supi σ0.idSN
        ⟪pub "SEAF", pub "UE", ⟪pub "K_seaf", σ0.K_seaf⟫⟫)) := by
      rw [eK]; exact act_full hj
    by_cases hu1 : ∃ a2 b2 i2, ActionAt trP.erase i2
        (LAction.user (Action.Commit a2 b2 ⟪pub "SEAF", pub "UE", ⟪pub "K_seaf", σ0.K_seaf⟫⟫)) ∧
        ¬i2 = pre0.length + seaf_receive_aca.nFresh
    · obtain ⟨a2, b2, i2, hi2, hne⟩ := hu1
      rcases Orig.seaf_kseaf_unique hd hes hl (toB hi) (toB hi2) with e | ⟨q, rq, A, R2, HX2, AU2, hq, -, hm⟩
      · exact absurd e.symm hne
      · exact .inr (secret (injected_key hinv (ofE hq hm)))
    · exact .inl ⟨j, hrun, act_lt hj, hu1⟩
  · exact .inr (.inl ⟨σ0.supi, _, j', act_full hj', hSU⟩)

/-- **`injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev`**, given `sqn_ue_unique` (proven in
    `AKABindSourcesProofs.lean`; the lemma's module combines them): the UE checked `f1(K_seaf, 'SEAF')`, which a
    SEAF made with that `K_seaf` (`confOk`; or `K_seaf` is known); that SEAF's `K_seaf` is an HSS session's (or
    was injected, then known: `kseaf_known`), for the UE's key, serving network and home network, and the SUPI
    it received in `aca` is the session's (the binding channel, `Orig.aca_bind`), the UE's; one key
    confirmation per `K_seaf` (`ue_conf_unique`). -/
theorem L2_core (huniq : sqn_ue_unique) : injectiveagreement_ue_seaf_kseaf_keyConf_noKeyRev_noChanRev := by
  intro tr h hlin hres a b t i hi
  have hu := huniq tr h hlin hres
  have hd : TraceDisjoint Fact Action := trace_disjoint
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable hd h
  have hl : LinearE es := (linear_build hd es).1 (hes_eq ▸ hlin)
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  have toB : ∀ {q : Nat} {x : LAction Action}, ActionAt trP.erase q x → ActionAt (build es) q x := by
    intro q x hx; rw [← hes_eq]; exact hx
  have ofE : ∀ {q : Nat} {ri : RuleInstance Action} {x : LAction Action}, es[q]? = some (.ev ri) →
      x ∈ ri.actions → ActionAt trP.erase q x := by
    intro q ri x hq hm; rw [hes_eq]; exact (actionAt_build hd es q _).2 ⟨ri, hq, hm⟩
  obtain ⟨ri, hri, -, hinvc⟩ := act_inv hinv hi
  have hok : confOk a b ⟪pub "UE", pub "SEAF", ⟪pub "K_seaf", t⟫⟫ ri.actions (trP.prefix i) := hinvc
  obtain ⟨⟨k, R, S, idHN, sqn, rfl, hsub, hk, huN, hH⟩, hA, hB, hcase⟩ := hok t rfl
  -- one key confirmation per `K_seaf`
  have hone : ¬∃ a2 b2 i2, ActionAt trP.erase i2
      (LAction.user (Action.CommitConf a2 b2 ⟪pub "UE", pub "SEAF", ⟪pub "K_seaf", kseafF k R b S⟫⟫)) ∧
      ¬i2 = i := by
    rintro ⟨a2, b2, i2, hi2, hne⟩
    exact hne (ue_conf_unique hinv hd hes hl hes_eq (by rw [← hes_eq]; exact hu) (toB hi) (toB hi2)).symm
  rcases hcase with ⟨X, ⟨r, hr⟩, hX⟩ | ⟨X, key, r, hr, hX⟩ | ⟨j, sn, s, hj⟩
  · exact .inr (.inr ⟨X, r, act_full hr, ri, hri, hX⟩)
  · exact .inr (.inl ⟨X, key, r, act_full hr, ri, hri, hX⟩)
  have hji := act_lt hj
  have hj' := act_full hj
  -- the SEAF's step behind the `Running`
  obtain ⟨ri0, hri0, hmem0⟩ := (actionAt_build hd es j _).1 (toB hj')
  obtain ⟨pre0, r0, σ0, hs0, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri0 hmem0
  bb_act_origin hact <;> bb_tag_simp hact
  obtain ⟨rfl, rfl, eK0⟩ := hact
  rcases Orig.aca_bind hd hes hl hstep with ⟨q, rq, R', HX', AU', hq, -, hm⟩ |
      ⟨p6, σ6, hs6, s6, eK6, hn6, sn6, ⟨u, hu6⟩, hcase2⟩
  · -- an injected `aia` with the UE's `K_seaf`: it is known
    have hc := injected_key hinv (ofE hq hm)
    rw [← eK0] at hc
    rcases kseaf_known hinv (subRel_prefix hsub) (kOk_later (Trace.prefix_le trP i) hk) huN hc with
      ⟨r, hr⟩ | ⟨r, hr, -⟩
    · exact .inr (.inr ⟨b, r, hr, ri, hri, hB⟩)
    · exact .inr (.inl ⟨a, k, r, hr, ri, hri, hA⟩)
  · have hltk : ltkOk σ6.supi σ6.idHN σ6.k σ6.sqn_root trP := stored_es hinv hes_eq hu6
    have e6 : kseafF σ6.k (hss_receive_air_send_aia.RAND (freshVec p6.length hss_receive_air_send_aia.nFresh))
        σ6.idSN (union(σ6.SqnHSS, pub "1")) = kseafF k R b S := eK6.symm.trans eK0.symm
    obtain ⟨rfl, -, esn, -⟩ := kseafF_inj e6
    obtain ⟨esu, ehn⟩ := subRel_unique hinv hltk.1 (subRel_prefix hsub)
    rcases hcase2 with ⟨q, rq, hq, hm⟩ | ⟨q, rq, hq, hm⟩ | hsupi
    · rw [← hn6, ehn] at hm
      exact .inr (.inr ⟨idHN, q, ofE hq hm, ri, hri, hH⟩)
    · rw [← sn6, esn] at hm
      exact .inr (.inr ⟨b, q, ofE hq hm, ri, hri, hB⟩)
    · have e1 : σ0.idSN = b := sn6.symm.trans esn
      have e2 : σ0.supi = a := hsupi.symm.trans esu
      rw [e1, e2] at hj'
      exact .inl ⟨_, hj', hji, hone⟩

end «5G_aka».BB
