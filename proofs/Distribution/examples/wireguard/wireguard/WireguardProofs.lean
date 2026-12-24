/-
  Design document §16 (D70): the lemmas `session_uniqueness` and `UKS_resistance` of
  `examples/wireguard/wireguard.spthy`, proven from the origin lemmas and `Linear`, without
  hypotheses and without labels.

  An initiator's `IKeys` comes from a `Handshake_Complete` step, which consumes the `'init'` state of
  its session; that state was stored by the `Handshake_Init` step whose fresh `~ekI` is in the
  stored chaining key `ci2 = h(<h(<h(<h('noise'), 'g'^~ekI, '1'>), …, '1'>), sisr, '1'>)`, and
  `IKeys`' key is `h(<h(<h(<h(<ci2, …>), …>), …>), psk, '1'>)`. Equal keys give equal `ci2`, so
  equal `'g'^~ekI`, so the same `Handshake_Init` step and the same linear state: the same event. A
  responder's `RConfirm` likewise: its key is the stored `cr6` of the `Handshake_Resp` step whose
  `'g'^~ekR` is inside it.

  `UKS_resistance`: an initiator's and a responder's equal keys have equal components; peeling the
  two hash chains gives the responder's `'g'^~ekR` as the initiator's peer ephemeral, the
  initiator's `'g'^~ekI` as the responder's peer ephemeral, and two Diffie-Hellman equations,
  `(g^ekR)^ltkI = pkI^ekR` and `pkR^ekI = (g^ekI)^ltkR`; the static keys `pkI = g^b`, `pkR = g^b'`
  come from `AddPublicKey` (the session's `F_StateInvariants`, one per session identifier), so
  `b = ltkI` and `b' = ltkR` (`dh2`).
-/
import Distribution.examples.wireguard.wireguard.Wireguard
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.DHNormal

open DY Tamarin
open Tamarin.Notation

namespace WireGuard

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Terms

The theory's AEAD equations have no role of the label library, so its proof setup does not apply;
the lemmas on terms below need only that no equation rewrites the symbols involved. -/

/-- A symbol that no equation rewrites (and that is not the multiset union, a DH symbol or
    exclusive or) is free. -/
theorem app_free' {f : String} {args : List Bytes}
    (hms : (sig.multiset && f == "union" || sig.dh && Semantics.Signature.dhSyms.contains f ||
      sig.xor && f == "xor") = false)
    (hf : f ∉ sig.rules.filterMap Semantics.RRule.root?) : Tamarin.app sig f args = node f args := by
  obtain ⟨⟨hms, hdh⟩, hxor⟩ := Bool.or_eq_false_iff.1 hms |>.imp_left Bool.or_eq_false_iff.1
  have hx : ¬ (sig.xor && decide (f = "xor")) = true := by simpa [beq_iff_eq] using hxor
  -- No bilinear pairing (`app`'s case for `pmult` and `em`).
  have hbp : (sig.dh && sig.bp && Semantics.Signature.bpSyms.contains f) = false := by simp [sig_bp]
  unfold Tamarin.app
  simp only [not_union hms, hdh, hbp, hx, Bool.false_eq_true, ↓reduceIte]
  have : sig.rules.findSome? (fun r => r.rewrite? f args) = none := by
    apply List.findSome?_eq_none_iff.2
    intro r hr
    cases hrw : r.rewrite? f args with
    | none => rfl
    | some b => exact (hf (List.mem_filterMap.2 ⟨r, hr, Semantics.RRule.root?_of_rewrite hrw⟩)).elim
  rw [this]
  rfl

theorem eh (xs : List Bytes) : app sig "h" xs = node "h" xs := app_free' rfl (by decide)
theorem ex (x e : Bytes) : x ^ₜ e = mkExp x e := app_exp rfl x e

theorem tuple_cons' (x y : Bytes) (rest : List Bytes) :
    tuple sig (x :: y :: rest) = node "pair" [x, tuple sig (y :: rest)] := by
  simp only [tuple]; exact app_free' rfl (by decide)

theorem tuple_head' {a b a' b' : Bytes} {r r' : List Bytes}
    (h : tuple sig (a :: b :: r) = tuple sig (a' :: b' :: r')) : a = a' := by
  rw [tuple_cons', tuple_cons'] at h
  have := (node_inj h).2
  simp only [List.cons.injEq] at this
  exact this.1

theorem pub_ne' {s t : String} (h : s ≠ t) : pub s ≠ pub t := fun e => h (pub_eq_pub.1 e)

theorem view_of_fresh' {x : Bytes} (h : isFresh x = true) : x.view? AppF = none := by
  cases hv : x.view? AppF with
  | none => rfl
  | some v =>
    exfalso
    rw [eq_node_of_view' hv] at h
    simp [isFresh, bytes_disjoint.rnd_node] at h

/-- Equal tuples of the same length have equal components. -/
theorem tuple_inj' : ∀ (xs ys : List Bytes), xs.length = ys.length → tuple sig xs = tuple sig ys → xs = ys
  | [], [], _, _ => rfl
  | [x], [y], _, h => by simpa [tuple] using h
  | x :: x2 :: xs, y :: y2 :: ys, hl, h => by
      rw [tuple_cons', tuple_cons'] at h
      have := (node_inj h).2
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨rfl, h2⟩ := this
      have := tuple_inj' (x2 :: xs) (y2 :: ys) (by simp only [List.length_cons] at hl ⊢; omega) h2
      rw [this]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | [_], _ :: _ :: _, hl, _ => by simp at hl
  | _ :: _ :: _, [_], hl, _ => by simp at hl

/-- One step of the chaining key. -/
abbrev H (c v : Bytes) : Bytes := h(⟪c, v, pub "1"⟫)

theorem H_inj {c v c' v' : Bytes} (h : H c v = H c' v') : c = c' ∧ v = v' := by
  simp only [H, eh] at h
  have h1 := (node_inj h).2
  simp only [List.cons.injEq, and_true] at h1
  have hl := tuple_inj' _ _ (by simp) h1
  injection hl with hc hl2
  injection hl2 with hv _
  exact ⟨hc, hv⟩

/-- `'g'^x = 'g'^y` for fresh `x`, `y`: `x = y`. -/
theorem gx_inj {x y : Bytes} (hx : isFresh x = true) (hy : isFresh y = true)
    (h : pub "g" ^ₜ x = pub "g" ^ₜ y) : x = y := by
  have e1 : mkExp (pub "g") x = node "exp" [pub "g", x] :=
    mkExp_atom (bytes_disjoint.app_lit _) (ne_one_of_view (view_of_fresh' hx))
  have e2 : mkExp (pub "g") y = node "exp" [pub "g", y] :=
    mkExp_atom (bytes_disjoint.app_lit _) (ne_one_of_view (view_of_fresh' hy))
  rw [ex, ex, e1, e2] at h
  have := (node_inj h).2
  simp only [List.cons.injEq, and_true, true_and] at this
  exact this

theorem pub_ne_tuple {s : String} {a b : Bytes} {r : List Bytes} (h : pub s = tuple sig (a :: b :: r)) : False := by
  rw [tuple_cons'] at h
  have := isPub_pub s
  rw [h] at this
  simp [isPub, bytes_disjoint.lit_node] at this

/-! ## The steps behind the keys -/

section

variable {es : List (Entry Fact Action)}

set_option maxHeartbeats 2000000 in
/-- A stored `'init'` state: from the `Handshake_Init` step whose fresh `~ekI` is in `ci2`. -/
theorem init_state_origin (hes : ReachableE rules es) {t : Nat} {id sidI ekI ci2 ki2 hi1 : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.L_State id ⟪pub "init", sidI, ekI, ci2, ki2, hi1⟫)))) :
    ∃ p w1 w2, t = p + Handshake_Init.nFresh + 1 + 0 ∧
      ci2 = H (H (H h(pub "noise") (pub "g" ^ₜ (freshValue (p + 1) 32))) w1) w2 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [AgentKeyGen, PSKKeyGen, PSK_reveal, AgentKey_reveal, EphKey_reveal] at hm; done)
  · simp only [AddPublicKey, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.L_State.injEq] at hf
      exact (pub_ne_tuple hf.2).elim
    | 1, _ => simp at hf
  · simp only [Handshake_Init, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.L_State.injEq] at hf
      have := tuple_inj' _ _ (by simp) hf.2
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨-, -, -, hci2, -, -⟩ := this
      exact ⟨pre.length, _, _, rfl, by (rw [← hci2]; try dsimp only [Handshake_Init.astat, Handshake_Init.ats, Handshake_Init.ci0, Handshake_Init.ci1, Handshake_Init.ci2, Handshake_Init.cii, Handshake_Init.eisr, Handshake_Init.ekI, Handshake_Init.hi0, Handshake_Init.hi1, Handshake_Init.hii, Handshake_Init.ki1, Handshake_Init.ki2, Handshake_Init.m1, Handshake_Init.pekI, Handshake_Init.pkI, Handshake_Init.pkISurrogate, Handshake_Init.sidI]; rw [freshVec_get _ _ 1 (by decide)])⟩
    | 1, _ => simp at hf
    | 2, _ => simp at hf
  · simp only [Handshake_Resp, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.L_State.injEq] at hf
      exact absurd (tuple_head' hf.2) (pub_ne' (by decide))
    | 1, _ => simp at hf
    | 2, _ => simp at hf
  · simp only [Handshake_Complete, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.L_State.injEq] at hf
      exact absurd (tuple_head' hf.2) (pub_ne' (by decide))
  · simp only [R_ConfirmedTransportMessage, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.L_State.injEq] at hf
      exact absurd (tuple_head' hf.2) (pub_ne' (by decide))

set_option maxHeartbeats 2000000 in
/-- A stored `'transport_unconfirmed'` state: from the `Handshake_Resp` step whose `'g'^~ekR` is in
    its chaining key. -/
theorem resp_state_origin (hes : ReachableE rules es) {t : Nat} {id sidR pekI pekR cr : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.L_State id ⟪pub "transport_unconfirmed", sidR, pekI, pekR, cr⟫)))) :
    ∃ p c2 v1 v2 v3, t = p + Handshake_Resp.nFresh + 1 + 0 ∧
      cr = H (H (H (H c2 (pub "g" ^ₜ (freshValue (p + 0) 32))) v1) v2) v3 := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [AgentKeyGen, PSKKeyGen, PSK_reveal, AgentKey_reveal, EphKey_reveal] at hm; done)
  · simp only [AddPublicKey, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.L_State.injEq] at hf
      exact (pub_ne_tuple hf.2).elim
    | 1, _ => simp at hf
  · simp only [Handshake_Init, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.L_State.injEq] at hf
      exact absurd (tuple_head' hf.2) (pub_ne' (by decide))
    | 1, _ => simp at hf
    | 2, _ => simp at hf
  · simp only [Handshake_Resp, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.L_State.injEq] at hf
      have := tuple_inj' _ _ (by simp) hf.2
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨-, -, -, -, hcr⟩ := this
      exact ⟨pre.length, _, _, _, _, rfl, by (rw [← hcr]; try dsimp only [Handshake_Resp.aempt, Handshake_Resp.astat, Handshake_Resp.ats, Handshake_Resp.cr0, Handshake_Resp.cr1, Handshake_Resp.cr2, Handshake_Resp.cr3, Handshake_Resp.cr4, Handshake_Resp.cr5, Handshake_Resp.cr6, Handshake_Resp.cri, Handshake_Resp.eier, Handshake_Resp.eisr, Handshake_Resp.ekR, Handshake_Resp.hr0, Handshake_Resp.hr1, Handshake_Resp.hr2, Handshake_Resp.hr3, Handshake_Resp.hri, Handshake_Resp.hrt, Handshake_Resp.kr1, Handshake_Resp.kr2, Handshake_Resp.kr6, Handshake_Resp.m1, Handshake_Resp.m2, Handshake_Resp.pekR, Handshake_Resp.pkR, Handshake_Resp.sidR, Handshake_Resp.sier]; rw [freshVec_get _ _ 0 (by decide)])⟩
    | 1, _ => simp at hf
    | 2, _ => simp at hf
  · simp only [Handshake_Complete, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.L_State.injEq] at hf
      exact absurd (tuple_head' hf.2) (pub_ne' (by decide))
  · simp only [R_ConfirmedTransportMessage, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.L_State.injEq] at hf
      exact absurd (tuple_head' hf.2) (pub_ne' (by decide))

set_option maxHeartbeats 2000000 in
/-- An `IKeys` event: a `Handshake_Complete` step that consumed an `'init'` state, whose `ci2` is inside
    the key. -/
theorem ikeys_step (hes : ReachableE rules es) {x : Nat} {pki pkr peki pekr psk ck : Bytes}
    (hx : ActionAt (build es) x (LAction.user (Action.IKeys ⟪pki, pkr, peki, pekr, psk, ck⟫))) :
    ∃ (ri : RuleInstance Action) (k : Nat) (id sidI ekI c2 ki2 hi1 v1 v2 v3 v4 : Bytes),
      es[x]? = some (.ev ri) ∧ ri.linear[0]? = some k ∧
      es[k]? = some (.st (.user (Fact.L_State id ⟪pub "init", sidI, ekI, c2, ki2, hi1⟫))) ∧
      ck = H (H (H (H c2 v1) v2) v3) v4 := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es x _).1 hx
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [AgentKeyGen, PSKKeyGen, PSK_reveal, AgentKey_reveal, EphKey_reveal, AddPublicKey,
    Handshake_Init, Handshake_Resp, R_ConfirmedTransportMessage] at hact; done)
  simp only [Handshake_Complete, List.mem_singleton, Action.IKeys.injEq] at hact
  have := tuple_inj' _ _ (by simp) hact
  simp only [List.cons.injEq, and_true] at this
  obtain ⟨-, -, -, -, -, rfl⟩ := this
  have hln : hs.length = 4 := by have := hstep.checks.1; simpa [Handshake_Complete] using this
  match hs, hln with
  | [h0, h1, h2, h3], _ =>
    have hf0 := (hstep.prem _ (List.getElem_mem (n := 0) (by simp [Handshake_Complete]))).2
    simp only [Handshake_Complete, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      Prem.fact] at hf0
    exact ⟨_, h0, σ.id, σ.sidI, σ.ekI, σ.ci2, σ.ki2, σ.hi1, _, _, _, _, hri,
      by simp [Rule.instAt, mkInstance, Handshake_Complete, Prem.isLinear], hf0, rfl⟩

set_option maxHeartbeats 2000000 in
/-- An `RConfirm` event: an `R_ConfirmedTransportMessage` step that consumed a
    `'transport_unconfirmed'` state with the key. -/
theorem rconfirm_step (hes : ReachableE rules es) {x : Nat} {pki pkr peki pekr psk ck : Bytes}
    (hx : ActionAt (build es) x (LAction.user (Action.RConfirm ⟪pki, pkr, peki, pekr, psk, ck⟫))) :
    ∃ (ri : RuleInstance Action) (k : Nat) (id sidR pekI pekR : Bytes),
      es[x]? = some (.ev ri) ∧ ri.linear[0]? = some k ∧
      es[k]? = some (.st (.user (Fact.L_State id ⟪pub "transport_unconfirmed", sidR, pekI, pekR, ck⟫))) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es x _).1 hx
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [AgentKeyGen, PSKKeyGen, PSK_reveal, AgentKey_reveal, EphKey_reveal, AddPublicKey,
    Handshake_Init, Handshake_Resp, Handshake_Complete] at hact; done)
  simp only [R_ConfirmedTransportMessage, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
    Action.RConfirm.injEq] at hact
  have := tuple_inj' _ _ (by simp) hact
  simp only [List.cons.injEq, and_true] at this
  obtain ⟨-, -, -, -, -, rfl⟩ := this
  have hln : hs.length = 4 := by have := hstep.checks.1; simpa [R_ConfirmedTransportMessage] using this
  match hs, hln with
  | [h0, h1, h2, h3], _ =>
    have hf0 := (hstep.prem _ (List.getElem_mem (n := 0) (by simp [R_ConfirmedTransportMessage]))).2
    simp only [R_ConfirmedTransportMessage, List.zip_cons_cons, List.zip_nil_right,
      List.getElem_cons_zero, Prem.fact] at hf0
    exact ⟨_, h0, σ.id, σ.sidR, σ.pekI, σ.pekR, hri,
      by simp [Rule.instAt, mkInstance, R_ConfirmedTransportMessage, Prem.isLinear], hf0⟩

/-! ### For `UKS_resistance` -/

/-- A stored `F_StateInvariants`: from `AddPublicKey`; the peer's key is `'g'^b` for a fresh `b`. -/
theorem stinv_origin (hes : ReachableE rules es) {t : Nat} {id psk ltk pk sisr : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.F_StateInvariants id psk ltk pk sisr)))) :
    ∃ b, isFresh b = true ∧ pk = pub "g" ^ₜ b := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [AgentKeyGen, PSKKeyGen, PSK_reveal, AgentKey_reveal, EphKey_reveal, Handshake_Init,
    Handshake_Resp, Handshake_Complete, R_ConfirmedTransportMessage] at hm; done)
  simp only [AddPublicKey, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ => simp at hf
  | 1, _ =>
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.F_StateInvariants.injEq] at hf
    exact ⟨σ.ltkB, hstep.wf.2.1, hf.2.2.2.1.symm⟩

/-- **One `F_StateInvariants` per session identifier**: stored by the `AddPublicKey` step that
    generated the identifier. -/
theorem stinv_unique (hes : ReachableE rules es) {t t' : Nat} {id psk ltk pk sisr psk' ltk' pk' sisr' : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.F_StateInvariants id psk ltk pk sisr))))
    (ht' : es[t']? = some (.st (.user (Fact.F_StateInvariants id psk' ltk' pk' sisr')))) :
    psk = psk' ∧ ltk = ltk' ∧ pk = pk' ∧ sisr = sisr' := by
  have key : ∀ (t : Nat) (psk ltk pk sisr : Bytes),
      es[t]? = some (Entry.st (LFact.user (Fact.F_StateInvariants id psk ltk pk sisr)) : Entry Fact Action) →
      ∃ pre σ hs, StepAt rules es pre AddPublicKey σ hs ∧ id = freshValue (pre.length + 0) 32 ∧
        Fact.F_StateInvariants id psk ltk pk sisr =
          (AddPublicKey.concs σ (freshVec pre.length AddPublicKey.nFresh))[1]'(by simp [AddPublicKey]) := by
    intro t psk ltk pk sisr ht
    obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
    have hm : _ ∈ _ := List.getElem_mem hc
    rw [hf] at hm
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [AgentKeyGen, PSKKeyGen, PSK_reveal, AgentKey_reveal, EphKey_reveal, Handshake_Init,
      Handshake_Resp, Handshake_Complete, R_ConfirmedTransportMessage] at hm; done)
    have hc2 : (AddPublicKey.concs σ (freshVec pre.length AddPublicKey.nFresh)).length = 2 := by simp [AddPublicKey]
    match c, hc with
    | 0, _ => simp [AddPublicKey] at hf
    | 1, _ =>
      refine ⟨pre, σ, hs, hstep, ?_, hf.symm⟩
      simp only [AddPublicKey, List.getElem_cons_succ, List.getElem_cons_zero, Fact.F_StateInvariants.injEq] at hf
      (rw [← hf.1]; try dsimp only [AddPublicKey.id, AddPublicKey.pkB]; rw [freshVec_get _ _ 0 (by decide)])
  obtain ⟨pre, σ, hs, hst, hid, he⟩ := key t psk ltk pk sisr ht
  obtain ⟨pre', σ', hs', hst', hid', he'⟩ := key t' psk' ltk' pk' sisr' ht'
  obtain ⟨hp, -, -⟩ := hst.fresh_unique rule_names_nodup hst' (by decide) (by decide) (hid.symm.trans hid')
  have := hst.conc_eq hst' hp 1 (by simp [AddPublicKey]) (by simp [AddPublicKey])
  rw [← he, ← he'] at this
  simp only [Fact.F_StateInvariants.injEq] at this
  exact this.2

set_option maxHeartbeats 2000000 in
/-- A stored `'init'` state, in full: the `Handshake_Init` step of the session, its chaining key and
    its `F_StateInvariants`. -/
theorem init_full (hes : ReachableE rules es) {t : Nat} {id sidI ekI ci2 ki2 hi1 : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.L_State id ⟪pub "init", sidI, ekI, ci2, ki2, hi1⟫)))) :
    ∃ (σ0 : Handshake_Init.Vars) (h1 : Nat), σ0.id = id ∧ isFresh ekI = true ∧
      ci2 = H (H (H h(pub "noise") (pub "g" ^ₜ ekI)) ((σ0.pkR) ^ₜ ekI)) σ0.sisr ∧
      es[h1]? = some (.st (.user (Fact.F_StateInvariants σ0.id σ0.psk σ0.ltkI σ0.pkR σ0.sisr))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [AgentKeyGen, PSKKeyGen, PSK_reveal, AgentKey_reveal, EphKey_reveal] at hm; done)
  · simp only [AddPublicKey, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.L_State.injEq] at hf
      exact (pub_ne_tuple hf.2).elim
    | 1, _ => simp at hf
  · simp only [Handshake_Init, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.L_State.injEq] at hf
      have := tuple_inj' _ _ (by simp) hf.2
      simp only [List.cons.injEq, and_true] at this
      obtain ⟨-, -, hek, hci2, -, -⟩ := this
      have hln : hs.length = 2 := by have := hstep.checks.1; simpa [Handshake_Init] using this
      match hs, hln with
      | [h0, h1], _ =>
        have hf1 := (hstep.prem _ (List.getElem_mem (n := 1) (by simp [Handshake_Init]))).2
        simp only [Handshake_Init, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_succ,
          List.getElem_cons_zero, Prem.fact] at hf1
        refine ⟨σ, h1, hf.1, ?_, ?_, hf1⟩
        · (rw [← hek]; try dsimp only [Handshake_Init.astat, Handshake_Init.ats, Handshake_Init.ci0, Handshake_Init.ci1, Handshake_Init.ci2, Handshake_Init.cii, Handshake_Init.eisr, Handshake_Init.ekI, Handshake_Init.hi0, Handshake_Init.hi1, Handshake_Init.hii, Handshake_Init.ki1, Handshake_Init.ki2, Handshake_Init.m1, Handshake_Init.pekI, Handshake_Init.pkI, Handshake_Init.pkISurrogate, Handshake_Init.sidI]; rw [freshVec_get _ _ 1 (by decide)]); exact isFresh_freshValue _
        · rw [← hci2, ← hek]
    | 1, _ => simp at hf
    | 2, _ => simp at hf
  · simp only [Handshake_Resp, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.L_State.injEq] at hf
      exact absurd (tuple_head' hf.2) (pub_ne' (by decide))
    | 1, _ => simp at hf
    | 2, _ => simp at hf
  · simp only [Handshake_Complete, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.L_State.injEq] at hf
      exact absurd (tuple_head' hf.2) (pub_ne' (by decide))
  · simp only [R_ConfirmedTransportMessage, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.L_State.injEq] at hf
      exact absurd (tuple_head' hf.2) (pub_ne' (by decide))

set_option maxHeartbeats 2000000 in
/-- An `IKeys` event, in full: its components and the facts its step read. -/
theorem ikeys_full (hes : ReachableE rules es) {x : Nat} {pki pkr peki pekr psk ck : Bytes}
    (hx : ActionAt (build es) x (LAction.user (Action.IKeys ⟪pki, pkr, peki, pekr, psk, ck⟫))) :
    ∃ (σ : Handshake_Complete.Vars) (k0 k2 : Nat),
      pki = pub "g" ^ₜ (σ.ltkI) ∧ pkr = σ.pkR ∧ peki = pub "g" ^ₜ (σ.ekI) ∧
      pekr = σ.pekR ∧ psk = σ.psk ∧
      ck = H (H (H (H σ.ci2 σ.pekR) ((σ.pekR) ^ₜ (σ.ekI))) ((σ.pekR) ^ₜ (σ.ltkI))) σ.psk ∧
      isFresh σ.ltkI = true ∧
      es[k0]? = some (.st (.user (Fact.L_State σ.id ⟪pub "init", σ.sidI, σ.ekI, σ.ci2, σ.ki2, σ.hi1⟫))) ∧
      es[k2]? = some (.st (.user (Fact.F_StateInvariants σ.id σ.psk σ.ltkI σ.pkR σ.sisr))) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es x _).1 hx
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [AgentKeyGen, PSKKeyGen, PSK_reveal, AgentKey_reveal, EphKey_reveal, AddPublicKey,
    Handshake_Init, Handshake_Resp, R_ConfirmedTransportMessage] at hact; done)
  simp only [Handshake_Complete, List.mem_singleton, Action.IKeys.injEq] at hact
  have := tuple_inj' _ _ (by simp) hact
  simp only [List.cons.injEq, and_true] at this
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := this
  have hln : hs.length = 4 := by have := hstep.checks.1; simpa [Handshake_Complete] using this
  match hs, hln with
  | [h0, h1, h2, h3], _ =>
    have hf0 := (hstep.prem _ (List.getElem_mem (n := 0) (by simp [Handshake_Complete]))).2
    have hf2 := (hstep.prem _ (List.getElem_mem (n := 2) (by simp [Handshake_Complete]))).2
    simp only [Handshake_Complete, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      List.getElem_cons_succ, Prem.fact] at hf0 hf2
    exact ⟨σ, h0, h2, rfl, rfl, rfl, rfl, rfl, rfl, hstep.wf.2.2.2.2.2.2.2.1, hf0, hf2⟩

set_option maxHeartbeats 2000000 in
/-- An `RKeys` event, in full: its components and the session's `F_StateInvariants`. -/
theorem rkeys_full (hes : ReachableE rules es) {x : Nat} {pki pkr peki pekr psk ck : Bytes}
    (hx : ActionAt (build es) x (LAction.user (Action.RKeys ⟪pki, pkr, peki, pekr, psk, ck⟫))) :
    ∃ (τ : Handshake_Resp.Vars) (e : Bytes) (k1 : Nat), isFresh e = true ∧ isFresh τ.ltkR = true ∧
      pki = τ.pkI ∧ pkr = pub "g" ^ₜ (τ.ltkR) ∧ peki = τ.pekI ∧ pekr = pub "g" ^ₜ e ∧
      psk = τ.psk ∧
      ck = H (H (H (H (H (H (H h(pub "noise") τ.pekI) ((τ.pekI) ^ₜ (τ.ltkR))) τ.sisr)
        (pub "g" ^ₜ e)) ((τ.pekI) ^ₜ e)) ((τ.pkI) ^ₜ e)) τ.psk ∧
      es[k1]? = some (.st (.user (Fact.F_StateInvariants τ.id τ.psk τ.ltkR τ.pkI τ.sisr))) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es x _).1 hx
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [AgentKeyGen, PSKKeyGen, PSK_reveal, AgentKey_reveal, EphKey_reveal, AddPublicKey,
    Handshake_Init, Handshake_Complete, R_ConfirmedTransportMessage] at hact; done)
  simp only [Handshake_Resp, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Action.RKeys.injEq] at hact
  have := tuple_inj' _ _ (by simp) hact
  simp only [List.cons.injEq, and_true] at this
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := this
  have hln : hs.length = 3 := by have := hstep.checks.1; simpa [Handshake_Resp] using this
  match hs, hln with
  | [h0, h1, h2], _ =>
    have hf1 := (hstep.prem _ (List.getElem_mem (n := 1) (by simp [Handshake_Resp]))).2
    simp only [Handshake_Resp, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      List.getElem_cons_succ, Prem.fact] at hf1
    refine ⟨σ, _, h1, ?_, hstep.wf.2.2.2.1, rfl, rfl, rfl, rfl, rfl, rfl, hf1⟩
    (try dsimp only [Handshake_Resp.aempt, Handshake_Resp.astat, Handshake_Resp.ats, Handshake_Resp.cr0, Handshake_Resp.cr1, Handshake_Resp.cr2, Handshake_Resp.cr3, Handshake_Resp.cr4, Handshake_Resp.cr5, Handshake_Resp.cr6, Handshake_Resp.cri, Handshake_Resp.eier, Handshake_Resp.eisr, Handshake_Resp.ekR, Handshake_Resp.hr0, Handshake_Resp.hr1, Handshake_Resp.hr2, Handshake_Resp.hr3, Handshake_Resp.hri, Handshake_Resp.hrt, Handshake_Resp.kr1, Handshake_Resp.kr2, Handshake_Resp.kr6, Handshake_Resp.m1, Handshake_Resp.m2, Handshake_Resp.pekR, Handshake_Resp.pkR, Handshake_Resp.sidR, Handshake_Resp.sier]; rw [freshVec_get _ _ 0 (by decide)]); exact isFresh_freshValue _

end

/-! ### Diffie-Hellman equations (as in `NAXOSeCKProofs`) -/

/-- A Diffie-Hellman atom: a fresh value. -/
def DA (x : Bytes) : Prop := dhFactors x = [(x, 1)] ∧ x ≠ node "one" []

theorem da_fresh {x : Bytes} (h : isFresh x = true) : DA x :=
  ⟨dhFactors_of_none (view_of_fresh' h), ne_one_of_view (view_of_fresh' h)⟩

theorem gxe {z : Bytes} (h : DA z) : pub "g" ^ₜ z = node "exp" [pub "g", z] := by
  rw [ex]; exact mkExp_atom (bytes_disjoint.app_lit _) h.2

theorem fw2 {p q : Bytes} (hp : DA p) (hq : DA q) (z : Bytes) :
    fw (dhFactors (mkMult [p, q])) z = (if p = z then 1 else 0) + (if q = z then 1 else 0) := by
  simp only [fw_mkMult, List.flatMap_cons, List.flatMap_nil, List.append_nil, fw_append, fw_atomic hp.1,
    fw_atomic hq.1]

theorem mult_ne_one {p q : Bytes} (hp : DA p) (hq : DA q) : mkMult [p, q] ≠ node "one" [] :=
  ne_one_of_fw (a := p) (by rw [fw2 hp hq]; by_cases e : q = p <;> simp [e])

theorem dhe {a b : Bytes} (ha : DA a) (hb : DA b) :
    (pub "g" ^ₜ a) ^ₜ b = node "exp" [pub "g", mkMult [a, b]] := by
  rw [gxe ha, ex, mkExp_exp hb.2 (mult_ne_one ha hb)]

/-- **Two key materials of atoms are equal only with the same exponents.** -/
theorem dh2 {a b c d : Bytes} (ha : DA a) (hb : DA b) (hc : DA c) (hd : DA d)
    (h : (pub "g" ^ₜ a) ^ₜ b = (pub "g" ^ₜ c) ^ₜ d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [dhe ha hb, dhe hc hd] at h
  have hM := (node_inj h).2
  simp only [List.cons.injEq, true_and, and_true] at hM
  have hf := congrArg (fun r => fw (dhFactors r) a) hM
  simp only [fw2 ha hb, fw2 hc hd] at hf
  have cancel : ∀ {p q : Bytes}, DA p → DA q → mkMult [p] = mkMult [q] → p = q :=
    fun hp hq h' => by rwa [mkMult_atom hp.1, mkMult_atom hq.1] at h'
  by_cases hac : c = a
  · subst hac
    rw [mkMult_comm c b, mkMult_comm c d] at hM
    exact .inl ⟨rfl, cancel hb hd (mkMult_cancel hM)⟩
  · by_cases had : d = a
    · subst had
      rw [mkMult_comm d b] at hM
      exact .inr ⟨rfl, cancel hb hc (mkMult_cancel hM)⟩
    · exfalso; revert hf; by_cases e1 : b = a <;> simp [hac, had, e1]

/-- **`UKS_resistance`**: equal keys of an initiator and a responder have equal components. -/
theorem UKS_resistance_proof : UKS_resistance := by
  intro tr h _ _ pki1 pki2 pkr1 pkr2 peki1 peki2 pekr1 pekr2 psk1 psk2 ck i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨σ, k0, k2, rfl, rfl, rfl, rfl, rfl, hck, hfl, hs0, hs2⟩ := ikeys_full hes hi
  obtain ⟨τ, e, kr, hfe, hflR, rfl, rfl, rfl, rfl, rfl, hckR, hsR⟩ := rkeys_full hes hj
  obtain ⟨σ0, h1, hid, hfeI, hci2, hs1⟩ := init_full hes hs0
  rw [hck] at hckR
  obtain ⟨a3, hpsk⟩ := H_inj hckR
  obtain ⟨a2, hlt⟩ := H_inj a3
  obtain ⟨a1, -⟩ := H_inj a2
  obtain ⟨a0, hpekR⟩ := H_inj a1
  rw [hci2] at a0
  obtain ⟨b1, -⟩ := H_inj a0
  obtain ⟨b0, heisr⟩ := H_inj b1
  obtain ⟨-, hpekI⟩ := H_inj b0
  -- the initiator's static key of the peer is the one of the `Handshake_Init` step
  rw [hid] at hs1
  obtain ⟨-, -, hpkR, -⟩ := stinv_unique hes hs1 hs2
  obtain ⟨b', hb', hpk'⟩ := stinv_origin hes hs1
  obtain ⟨b, hb, hpk⟩ := stinv_origin hes hsR
  refine ⟨?_, ?_, hpekI, hpekR, hpsk⟩
  · -- `(g^ekR)^ltkI = pkI^ekR` with `pkI = g^b`
    rw [hpekR, hpk] at hlt
    rw [hpk]
    rcases dh2 (da_fresh hfe) (da_fresh hfl) (da_fresh hb) (da_fresh hfe) hlt with ⟨h1, h2⟩ | ⟨-, h2⟩
    · rw [h2, h1]
    · rw [h2]
  · -- `pkR^ekI = (g^ekI)^ltkR` with `pkR = g^b'`
    rw [← hpekI, hpk'] at heisr
    rw [← hpkR, hpk']
    rcases dh2 (da_fresh hb') (da_fresh hfeI) (da_fresh hfeI) (da_fresh hflR) heisr with ⟨h1, h2⟩ | ⟨h1, -⟩
    · rw [h1, h2]
    · rw [h1]

/-- **`session_uniqueness`**: two initiator sessions (or two confirmed responder sessions) with the
    same key are the same event: the key holds the session's ephemeral `'g'^~ek`, which names the
    step that stored the session's linear state. -/
theorem session_uniqueness_proof : session_uniqueness := by
  intro tr h hlin _
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  refine ⟨fun pki pkr peki pekr psk ck i hi ⟨peki2, pekr2, k, hk, hne⟩ => hne ?_,
    fun pki pkr peki pekr psk ck i hi ⟨peki2, pekr2, psk2, k, hk, hne⟩ => hne ?_⟩
  · obtain ⟨r1, k1, _, _, _, c1, _, _, _, _, _, _, hr1, hl1, hs1, hck1⟩ := ikeys_step hes hi
    obtain ⟨r2, k2, _, _, _, c2, _, _, _, _, _, _, hr2, hl2, hs2, hck2⟩ := ikeys_step hes hk
    obtain ⟨p1, _, _, rfl, hc1⟩ := init_state_origin hes hs1
    obtain ⟨p2, _, _, rfl, hc2⟩ := init_state_origin hes hs2
    rw [hck1] at hck2
    obtain ⟨e3, -⟩ := H_inj hck2
    obtain ⟨e2, -⟩ := H_inj e3
    obtain ⟨e1, -⟩ := H_inj e2
    obtain ⟨e0, -⟩ := H_inj e1
    rw [hc1, hc2] at e0
    obtain ⟨g2, -⟩ := H_inj e0
    obtain ⟨g1, -⟩ := H_inj g2
    obtain ⟨-, g0⟩ := H_inj g1
    have hp := (freshValue_inj₂ (gx_inj (isFresh_freshValue _) (isFresh_freshValue _) g0)).1
    have hk' : p1 + Handshake_Init.nFresh + 1 + 0 = p2 + Handshake_Init.nFresh + 1 + 0 := by omega
    rw [hk'] at hl1
    exact (hl _ _ 0 0 _ r2 r1 hr2 hr1 hl2 hl1).1
  · obtain ⟨r1, k1, _, _, _, _, hr1, hl1, hs1⟩ := rconfirm_step hes hi
    obtain ⟨r2, k2, _, _, _, _, hr2, hl2, hs2⟩ := rconfirm_step hes hk
    obtain ⟨p1, _, _, _, _, rfl, hc1⟩ := resp_state_origin hes hs1
    obtain ⟨p2, _, _, _, _, rfl, hc2⟩ := resp_state_origin hes hs2
    rw [hc1] at hc2
    obtain ⟨e2, -⟩ := H_inj hc2
    obtain ⟨e1, -⟩ := H_inj e2
    obtain ⟨e0, -⟩ := H_inj e1
    obtain ⟨-, g0⟩ := H_inj e0
    have hp := (freshValue_inj₂ (gx_inj (isFresh_freshValue _) (isFresh_freshValue _) g0)).1
    have hk' : p1 + Handshake_Resp.nFresh + 1 + 0 = p2 + Handshake_Resp.nFresh + 1 + 0 := by omega
    rw [hk'] at hl1
    exact (hl _ _ 0 0 _ r2 r1 hr2 hr1 hl2 hl1).1

end WireGuard
