/-
  Design document §16: the uniqueness facts behind `injectiveagreement_hss_ue_kseaf_noKeyRev` and
  `injectiveagreement_hss_seaf_kseaf_noChanRev` of
  examples/ccs18-5G/5G-AKA-nonBindingChannel/5G_AKA.spthy (5G AKA, CCS'18), from the origins of stored facts
  and events (`TamarinDyLean/Traces/Origin.lean`, the origin kit, D82), for the label proofs (`AKALabelProofs.lean`):
  one HSS step logs `Src(RAND, AUTN)` for its fresh `RAND`, and the HSS's commits on one `K_seaf` (with the
  UE, or with the SEAF) are one step (`K_seaf` names the fresh `RAND`, which names the `St_1_HSS` that the step consumes).
-/
import Distribution.examples.ccs18_5G._5G_AKA_nonBindingChannel._5G_AKA.AKAInvSetup
import TamarinDyLean.Traces.Origin
import TamarinDyLean.Replay.Checks

open DY Tamarin
open Tamarin.Notation

namespace «5G_aka»

-- origins of stored facts and their uniqueness (D82)
#tamarin_origin_kit

namespace Orig

set_option hygiene false in
/-- The steps behind an action `h ∈ r.actions …` of a step `hstep`: one goal per rule that logs it. -/
macro "act_origin" h:ident : tactic => `(tactic|
  (rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [send_secure, receive_secure, secureChannel_compromised_in, secureChannel_compromised_out, init_servNet, init_homeNet, add_subscription, reveal_Ltk_Sym, reveal_Ltk_Sqn, reveal_Ltk_supi, reveal_sk_HN, ue_sqn_increase, ue_send_attachReq, seaf_receive_attachReq_send_air, hss_receive_air_send_aia, seaf_receive_aia_send_authReq, ue_receive_authReq_freshness_success_send_authResp, ue_receive_authReq_fail_freshness_send_sync_failure, seaf_receive_authResp_send_ac, seaf_receive_syncFailure_send_authSync, hss_receive_ac_send_aca, seaf_receive_aca, hss_receive_authSync, ue_key_confirmation, seaf_key_confirmation_check] at $h:ident))

theorem node_eq' {f g : String} {a b : List Bytes} : node f a = node g b ↔ f = g ∧ a = b :=
  ⟨node_inj, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

theorem tup1 (x : Bytes) : tuple sig [x] = x := rfl

/-- Refute (or decompose) equations between tagged tuples. -/
macro "tag_simp" h:ident : tactic => `(tactic|
  ((simp only [tuple_cons sig_known rfl, tup1, node_eq', List.cons.injEq, pub_eq_pub] at $h:ident) <;>
    (try simp at $h:ident)))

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

/-- The secure channel from the HSS step at position `P` to the `RcvS` at `w`: the `send_secure` step that
    consumes the step's `SndS`, and the `receive_secure` step that consumes its `Sec`. -/
def RcvChain (es : List (Entry Fact Action)) (P w : Nat) : Prop :=
  ∃ (p4 : List (Entry Fact Action)) (σ4 : send_secure.Vars) (p3 : List (Entry Fact Action))
    (σ3 : receive_secure.Vars),
    StepAt rules es p4 send_secure σ4 [P + hss_receive_air_send_aia.nFresh + 1 + 2] ∧
    StepAt rules es p3 receive_secure σ3 [p4.length + send_secure.nFresh + 1 + 0] ∧
    w = p3.length + receive_secure.nFresh + 1 + 0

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
  act_origin hact
  obtain ⟨rfl, rfl⟩ := hact
  have hstep1 := hstep
  clear hstep
  obtain ⟨ri', hri', hmem'⟩ := (actionAt_build hd es j2 _).1 h2
  obtain ⟨pre', r', σ', hs', hstep, rfl, rfl, hact'⟩ := user_action_origin hes hri' hmem'
  act_origin hact'
  obtain ⟨e1, rfl⟩ := hact'
  have hp := hss_receive_air_send_aia.unique_RAND hes hl hstep1 hstep e1
  have hi := hstep1.inst_eq hstep hp
  rw [← hi] at hmem'
  simp [Rule.instAt, mkInstance, hss_receive_air_send_aia] at hmem'
  exact hmem'.symm

/-- **The HSS's commits on one `K_seaf` with the UE are one step**: `K_seaf` names the fresh `RAND` of the
    `St_1_HSS` that the step consumes, which one step stored. -/
theorem hss_kseaf_unique {i i2 : Nat} {a b a2 b2 t : Bytes}
    (h1 : ActionAt (build es) i (.user (Action.Commit a b ⟪pub "HSS", pub "UE", ⟪pub "K_seaf", t⟫⟫)))
    (h2 : ActionAt (build es) i2 (.user (Action.Commit a2 b2 ⟪pub "HSS", pub "UE", ⟪pub "K_seaf", t⟫⟫))) :
    i = i2 := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 h1
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  act_origin hact <;> tag_simp hact
  obtain ⟨-, -, rfl⟩ := hact
  have hstep1 := hstep
  clear hstep
  obtain ⟨ri', hri', hmem'⟩ := (actionAt_build hd es i2 _).1 h2
  obtain ⟨pre', r', σ', hs', hstep, rfl, rfl, hact'⟩ := user_action_origin hes hri' hmem'
  act_origin hact' <;> tag_simp hact'
  have e : kseaf σ.k σ.RAND σ.idSN (xor(σ.Sqn, f5(σ.k, σ.RAND))) =
      kseaf σ'.k σ'.RAND σ'.idSN (xor(σ'.Sqn, f5(σ'.k, σ'.RAND))) := hact'.2.2
  obtain ⟨-, eR, -, -⟩ := kseaf_inj e
  have hln : hs.length = 2 := by have := hstep1.checks.1; simpa [hss_receive_ac_send_aca] using this
  have hln' : hs'.length = 2 := by have := hstep.checks.1; simpa [hss_receive_ac_send_aca] using this
  match hs, hln, hstep1, hs', hln', hstep with
  | [u0, u1], _, h1', [v0, v1], _, h2' =>
    obtain ⟨-, hu⟩ := h1'.prem _ (List.getElem_mem (n := 0) (by simp [hss_receive_ac_send_aca]))
    obtain ⟨-, hv⟩ := h2'.prem _ (List.getElem_mem (n := 0) (by simp [hss_receive_ac_send_aca]))
    simp only [hss_receive_ac_send_aca, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      Prem.fact] at hu hv
    rw [← eR] at hv
    obtain rfl := same_St_1_HSS_9 hes hl hu hv
    have hp := h1'.same_of_linear hl h2' (k := 0) (u := u0)
      (by simp [Rule.instAt, mkInstance, hss_receive_ac_send_aca, Prem.isLinear])
      (by simp [Rule.instAt, mkInstance, hss_receive_ac_send_aca, Prem.isLinear])
    omega

/-- **The HSS's commits on one `K_seaf` with the SEAF are one step**: `K_seaf` names the fresh `RAND` of the
    `St_1_HSS` that the step consumes, which one step stored. -/
theorem hss_kseaf_unique_seaf {i i2 : Nat} {a b a2 b2 t : Bytes}
    (h1 : ActionAt (build es) i (.user (Action.Commit a b ⟪pub "HSS", pub "SEAF", ⟪pub "K_seaf", t⟫⟫)))
    (h2 : ActionAt (build es) i2 (.user (Action.Commit a2 b2 ⟪pub "HSS", pub "SEAF", ⟪pub "K_seaf", t⟫⟫))) :
    i = i2 := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 h1
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  act_origin hact <;> tag_simp hact
  obtain ⟨-, -, rfl⟩ := hact
  have hstep1 := hstep
  clear hstep
  obtain ⟨ri', hri', hmem'⟩ := (actionAt_build hd es i2 _).1 h2
  obtain ⟨pre', r', σ', hs', hstep, rfl, rfl, hact'⟩ := user_action_origin hes hri' hmem'
  act_origin hact' <;> tag_simp hact'
  have e : kseaf σ.k σ.RAND σ.idSN (xor(σ.Sqn, f5(σ.k, σ.RAND))) =
      kseaf σ'.k σ'.RAND σ'.idSN (xor(σ'.Sqn, f5(σ'.k, σ'.RAND))) := hact'.2.2
  obtain ⟨-, eR, -, -⟩ := kseaf_inj e
  have hln : hs.length = 2 := by have := hstep1.checks.1; simpa [hss_receive_ac_send_aca] using this
  have hln' : hs'.length = 2 := by have := hstep.checks.1; simpa [hss_receive_ac_send_aca] using this
  match hs, hln, hstep1, hs', hln', hstep with
  | [u0, u1], _, h1', [v0, v1], _, h2' =>
    obtain ⟨-, hu⟩ := h1'.prem _ (List.getElem_mem (n := 0) (by simp [hss_receive_ac_send_aca]))
    obtain ⟨-, hv⟩ := h2'.prem _ (List.getElem_mem (n := 0) (by simp [hss_receive_ac_send_aca]))
    simp only [hss_receive_ac_send_aca, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      Prem.fact] at hu hv
    rw [← eR] at hv
    obtain rfl := same_St_1_HSS_9 hes hl hu hv
    have hp := h1'.same_of_linear hl h2' (k := 0) (u := u0)
      (by simp [Rule.instAt, mkInstance, hss_receive_ac_send_aca, Prem.isLinear])
      (by simp [Rule.instAt, mkInstance, hss_receive_ac_send_aca, Prem.isLinear])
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

/-- A channel from one HSS step ends in one `RcvS`. -/
theorem rcv_down {P w w' : Nat} (h1 : RcvChain es P w) (h2 : RcvChain es P w') : w = w' := by
  obtain ⟨p4, σ4, p3, σ3, s4, s3, rfl⟩ := h1
  obtain ⟨q4, τ4, q3, τ3, t4, t3, rfl⟩ := h2
  have e4 := s4.same_of_linear hl t4 (k := 0) (u := P + hss_receive_air_send_aia.nFresh + 1 + 2)
    (by simp [Rule.instAt, mkInstance, send_secure, Prem.isLinear])
    (by simp [Rule.instAt, mkInstance, send_secure, Prem.isLinear])
  have e3 := s3.same_of_linear hl t3 (k := 0) (u := p4.length + send_secure.nFresh + 1 + 0)
    (by simp [Rule.instAt, mkInstance, receive_secure, Prem.isLinear])
    (by rw [e4]; simp [Rule.instAt, mkInstance, receive_secure, Prem.isLinear])
  omega

/-- **The SEAF's commit on `K_seaf` with the HSS**, back to the `aia` it received: the event logs the
    SEAF's `Secret` of the key, and its chain consumed a `RcvS` of an `aia` with that `K_seaf`. -/
theorem aca_up {i : Nat} {a b t : Bytes}
    (h1 : ActionAt (build es) i (.user (Action.Commit a b ⟪pub "SEAF", pub "HSS", ⟪pub "K_seaf", t⟫⟫))) :
    ∃ w A B R HX AU, AcaChain es i w ∧
      es[w]? = some (.st (.user (Fact.RcvS A B ⟪pub "aia", ⟪R, HX, t, AU⟫⟫))) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 h1
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  act_origin hact <;> tag_simp hact
  obtain ⟨-, -, rfl⟩ := hact
  have hln : hs.length = 2 := by have := hstep.checks.1; simpa [seaf_receive_aca] using this
  match hs, hln, hstep with
  | [x0, x1], _, h0 =>
    obtain ⟨-, hu⟩ := h0.prem _ (List.getElem_mem (n := 0) (by simp [seaf_receive_aca]))
    simp only [seaf_receive_aca, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hu
    obtain ⟨p1, σ1, hs1, s1, rfl, -, -, -, -, -, -, -, eK1⟩ := origin_St_3_SEAF hes hu
    have hln1 : hs1.length = 2 := by have := s1.checks.1; simpa [seaf_receive_authResp_send_ac] using this
    match hs1, hln1, s1 with
    | [y0, y1], _, s1 =>
      obtain ⟨-, hv⟩ := s1.prem _ (List.getElem_mem (n := 0) (by simp [seaf_receive_authResp_send_ac]))
      simp only [seaf_receive_authResp_send_ac, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
        Prem.fact] at hv
      obtain ⟨p2, σ2, hs2, s2, rfl, -, -, -, -, -, -, -, eK2⟩ := origin_St_2_SEAF hes hv
      have hln2 : hs2.length = 2 := by have := s2.checks.1; simpa [seaf_receive_aia_send_authReq] using this
      match hs2, hln2, s2 with
      | [z0, z1], _, s2 =>
        obtain ⟨-, hw⟩ := s2.prem _ (List.getElem_mem (n := 1) (by simp [seaf_receive_aia_send_authReq]))
        simp only [seaf_receive_aia_send_authReq, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
          List.getElem_cons_succ, Prem.fact] at hw
        refine ⟨z1, σ2.idHN, σ2.idSN, σ2.RAND, σ2.HXRES_star, σ2.AUTN, ⟨p2, σ2, z0, p1, σ1, y1, pre, σ, x1, s2, s1, h0, rfl⟩, ?_⟩
        rw [hw, ← eK1, ← eK2]

omit hd hl in
/-- **Where the `aia` that a SEAF received comes from**: the `SndS` of an HSS step, whose `K_seaf` it carries,
    through the secure channel, or the attacker injected it (logging `Injected`). -/
theorem rcv_origin {w : Nat} {A B R HX t AU : Bytes}
    (hw : es[w]? = some (.st (.user (Fact.RcvS A B ⟪pub "aia", ⟪R, HX, t, AU⟫⟫)))) :
    (∃ (p6 : List (Entry Fact Action)) (σ6 : hss_receive_air_send_aia.Vars) (hs6 : List Nat),
      StepAt rules es p6 hss_receive_air_send_aia σ6 hs6 ∧
      t = hss_receive_air_send_aia.K_seaf σ6 (freshVec p6.length hss_receive_air_send_aia.nFresh) ∧
      RcvChain es p6.length w) ∨
    (∃ (q : Nat) (ri : RuleInstance Action), es[q]? = some (.ev ri) ∧
      LAction.user (Action.Injected ⟪pub "aia", ⟪R, HX, t, AU⟫⟫) ∈ ri.actions) := by
  obtain ⟨p3, σ3, hs3, s3, rfl, e0, e1, e2⟩ := origin_RcvS hes hw
  have hln3 : hs3.length = 1 := by have := s3.checks.1; simpa [receive_secure] using this
  match hs3, hln3, s3 with
  | [x0], _, s3 =>
    obtain ⟨-, hx⟩ := s3.prem _ (List.getElem_mem (n := 0) (by simp [receive_secure]))
    simp only [receive_secure, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hx
    rw [e0, e1, e2] at hx
    rcases origin_Sec hes hx with ⟨p4, σ4, hs4, s4, rfl, f0, f1, f2⟩ | ⟨p5, σ5, hs5, s5, rfl, f0, f1, f2⟩
    · have hln4 : hs4.length = 1 := by have := s4.checks.1; simpa [send_secure] using this
      match hs4, hln4, s4 with
      | [y0], _, s4 =>
        obtain ⟨-, hy⟩ := s4.prem _ (List.getElem_mem (n := 0) (by simp [send_secure]))
        simp only [send_secure, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero, Prem.fact] at hy
        rw [f0, f1, f2] at hy
        rcases origin_SndS hes hy with ⟨p6, σ6, hs6, s6, rfl, -, -, e⟩ | ⟨p6, σ6, hs6, s6, rfl, -, -, e⟩ |
            ⟨p6, σ6, hs6, s6, rfl, -, -, e⟩ | ⟨p6, σ6, hs6, s6, rfl, -, -, e⟩ | ⟨p6, σ6, hs6, s6, rfl, -, -, e⟩
        all_goals first
          | (exfalso; tag_simp e; done)
          | (left
             refine ⟨p6, σ6, hs6, s6, ?_, ⟨p4, σ4, p3, σ3, s4, s3, rfl⟩⟩
             tag_simp e
             exact e.2.2.1.symm)
    · right
      refine ⟨p5.length + secureChannel_compromised_in.nFresh, _, s5.event, ?_⟩
      rw [← f2]
      simp [Rule.instAt, mkInstance, secureChannel_compromised_in]

/-- **The SEAF's commits on one `K_seaf` with the HSS are one step**, or the attacker injected an `aia` with
    that `K_seaf`: both chains come from HSS steps with the `RAND` of `K_seaf`, which is one step, whose
    `SndS` reaches one `RcvS` and one commit. -/
theorem seaf_kseaf_unique {i i2 : Nat} {a b a2 b2 t : Bytes}
    (h1 : ActionAt (build es) i (.user (Action.Commit a b ⟪pub "SEAF", pub "HSS", ⟪pub "K_seaf", t⟫⟫)))
    (h2 : ActionAt (build es) i2 (.user (Action.Commit a2 b2 ⟪pub "SEAF", pub "HSS", ⟪pub "K_seaf", t⟫⟫))) :
    i = i2 ∨ ∃ (q : Nat) (ri : RuleInstance Action) (R HX AU : Bytes), es[q]? = some (.ev ri) ∧
      LAction.user (Action.Injected ⟪pub "aia", ⟪R, HX, t, AU⟫⟫) ∈ ri.actions := by
  obtain ⟨w1, A1, B1, R1, HX1, AU1, c1, hw1⟩ := aca_up hd hes hl h1
  obtain ⟨w2, A2, B2, R2, HX2, AU2, c2, hw2⟩ := aca_up hd hes hl h2
  rcases rcv_origin hes hw1 with ⟨p6, σ6, hs6, s6, et1, r1⟩ | ⟨q, ri, hq, hm⟩
  · rcases rcv_origin hes hw2 with ⟨p7, σ7, hs7, s7, et2, r2⟩ | ⟨q, ri, hq, hm⟩
    · have e : kseaf σ6.k (hss_receive_air_send_aia.RAND (freshVec p6.length hss_receive_air_send_aia.nFresh))
            σ6.idSN (xor(union(σ6.SqnHSS, pub "1"),
              f5(σ6.k, hss_receive_air_send_aia.RAND (freshVec p6.length hss_receive_air_send_aia.nFresh)))) =
          kseaf σ7.k (hss_receive_air_send_aia.RAND (freshVec p7.length hss_receive_air_send_aia.nFresh))
            σ7.idSN (xor(union(σ7.SqnHSS, pub "1"),
              f5(σ7.k, hss_receive_air_send_aia.RAND (freshVec p7.length hss_receive_air_send_aia.nFresh)))) :=
        et1.symm.trans et2
      obtain ⟨-, eR, -, -⟩ := kseaf_inj e
      have hp := hss_receive_air_send_aia.unique_RAND hes hl s6 s7 eR
      rw [hp] at r1
      exact .inl (aca_down hd hes hl c1 (rcv_down hd hes hl r1 r2 ▸ c2))
    · exact .inr ⟨q, ri, R2, HX2, AU2, hq, hm⟩
  · exact .inr ⟨q, ri, R1, HX1, AU1, hq, hm⟩

/-- The SEAF's commit on `K_seaf` with the HSS logs the SEAF's `Secret` of the key. -/
theorem aca_secret {i : Nat} {a b t : Bytes}
    (h1 : ActionAt (build es) i (.user (Action.Commit a b ⟪pub "SEAF", pub "HSS", ⟪pub "K_seaf", t⟫⟫))) :
    ActionAt (build es) i (.user (Action.Secret ⟪pub "SEAF", a⟫ (pub "key") t)) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 h1
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  act_origin hact <;> tag_simp hact
  obtain ⟨rfl, -, rfl⟩ := hact
  exact (actionAt_build hd es _ _).2 ⟨_, hri, by simp [Rule.instAt, mkInstance, seaf_receive_aca]⟩

end Uniq

end Orig

end «5G_aka»
