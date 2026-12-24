/-
  Design document §16 (D70): the lemmas `secretSskD`, `EligVerif` and `ballotsFromVoters_HE` of
  `examples/thesis-LaraSchmid-evoting/chapter5_HumanErrors/aletheaD_vot_HE_ShHh.spthy`, proven with Bob DyLean's methodology, without hypotheses.

  Labels as for `secretSskD`: the long-term keys of `X` are corrupt iff `X = 'S'`, so the device key
  `sskD1` is secret. The device sends its ballot `<'b', sg(m, sskD1)>` to the voter over the secure
  channel, where it need not be publishable; the (possibly untrained) human may keep it in its
  knowledge (`HK`) and send it on, over the secure channel or in the clear, but only with
  `Send(H, A, <'b', sg(m, sskD1)>)`, which the voter's `H_2` step also logs. The signature predicate
  says this, and that `m = encp(v, r, p)` for a vote `<'v', v>` that `'H1'` sent to the device.
  The auditor learns the device key and the tally from the board, over the authentic channel.
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter5_HumanErrors.aletheaD_vot_HE_ShHh.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace aletheaD_vot_HE_ShHh

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-- `m = encp(v, r, p)` for a vote `<'v', v>` that `'H1'` sent. -/
def votedBy (m : Bytes) (tr : ExecTrace) : Prop :=
  ∃ v r p D j, m = encp(v, r, p) ∧
    ActionAt tr j (LAction.user (Action.Send (pub "H1") D ⟪pub "v", v⟫))

/-- A ballot `sg(m, k)` under a device key `k` (`SecretKeyD(k)`) was sent with `Send(H, A, <'b', _>)`. -/
def fwd (m : Bytes) (tr : ExecTrace) : Prop :=
  ∃ H A k j i, ActionAt tr j (LAction.user (Action.Send H A ⟪pub "b", sg(m, k)⟫)) ∧
    ActionAt tr i (LAction.user (Action.SecretKeyD k))

theorem votedBy_later {m : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : votedBy m tr1) : votedBy m tr2 :=
  let ⟨v, r, p, D, j, hm, hj⟩ := h
  ⟨v, r, p, D, j, hm, actionAt_later hle hj⟩

theorem fwd_later {m : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : fwd m tr1) : fwd m tr2 :=
  let ⟨H, A, k, j, i, hj, hi⟩ := h
  ⟨H, A, k, j, i, actionAt_later hle hj, actionAt_later hle hi⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ m tr := votedBy m tr.erase ∧ fwd m tr.erase
  commit _ := False
  hashPred _ _ := False

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by
    intro _ _ _ _ _ tr1 tr2 _ hle h
    exact ⟨votedBy_later (Trace.erase.mono tr1 tr2 hle) h.1, fwd_later (Trace.erase.mono tr1 tr2 hle) h.2⟩
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- The label of the long-term keys of `X`: corrupt iff `X` is the server `'S'`. -/
def ltkLabel (X : Bytes) : Label := Label.ofProp (X = pub "S")

/-- A long-term key of `X`. -/
def keyOf (X l : Bytes) (tr : ProofTrace) : Prop :=
  l.Invariant tr ∧ l.label tr = ltkLabel X ∧ l.HasUsage Usage.nothing tr

/-- The device key of `Setup`, with its pseudonym. -/
def devKey (k : Bytes) (tr : ProofTrace) : Prop :=
  keyOf (pub "D1") k tr ∧ (∃ i, ActionAt tr.erase i (LAction.user (Action.SecretKeyD k))) ∧
    ∃ s, ActionAt tr.erase s (LAction.user (Action.Pseudonym (pub "H1") pk(k)))

theorem devKey_later {k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : devKey k tr1) : devKey k tr2 :=
  have he := Trace.erase.mono tr1 tr2 hle
  ⟨lift3 hle h.1, let ⟨i, hi⟩ := h.2.1; ⟨i, actionAt_later he hi⟩, let ⟨s, hs⟩ := h.2.2; ⟨s, actionAt_later he hs⟩⟩

/-- A device's ballot `sg(m, k)`: publishable `m` encrypting the voter's vote, under a device key. -/
def devBallot (x : Bytes) (tr : ProofTrace) : Prop :=
  ∃ m k, x = sg(m, k) ∧ m.Publishable tr ∧ devKey k tr ∧ votedBy m tr.erase

theorem devBallot_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : devBallot x tr1) :
    devBallot x tr2 :=
  let ⟨m, k, hx, hm, hk, hv⟩ := h
  ⟨m, k, hx, Bytes.Publishable.mono_fast _ _ _ hle hm, devKey_later hle hk, votedBy_later (Trace.erase.mono _ _ hle) hv⟩

/-- A message `y` on the secure channel from `A` to `B`: publishable, and sent with `Send` by the
    voter; or a device's ballot `<'b', x>`. -/
def chanS (A B y : Bytes) (tr : ProofTrace) : Prop :=
  (y.Publishable tr ∧ (A = pub "H1" → ∃ j, ActionAt tr.erase j (LAction.user (Action.Send A B y)))) ∨
    ∃ x, y = ⟪pub "b", x⟫ ∧ devBallot x tr

theorem chanS_later {A B y : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : chanS A B y tr1) :
    chanS A B y tr2 := by
  rcases h with ⟨h, hs⟩ | ⟨x, hy, hx⟩
  · exact .inl ⟨Bytes.Publishable.mono_fast _ _ _ hle h,
      fun hA => let ⟨j, hj⟩ := hs hA; ⟨j, actionAt_later (Trace.erase.mono _ _ hle) hj⟩⟩
  · exact .inr ⟨x, hy, devBallot_later hle hx⟩

/-- A message `m` on the authentic channel of `A`: publishable; the device key, if it is
    `<'spkD', pk(k)>`, logged by `BB_pskDs`; logged by `BB_tal`, if it is the board's tally. -/
def authInv (A m : Bytes) (tr : ProofTrace) : Prop :=
  m.Publishable tr ∧
    (∀ U, m = ⟪pub "spkD", U⟫ → (∀ k, U = pk(k) → devKey k tr) ∧
      ∃ j, ActionAt tr.erase j (LAction.user (Action.BB_pskDs (pub "BB") m))) ∧
    ∀ V, m = ⟪pub "vs", V⟫ → A = pub "BB" → ∃ j, ActionAt tr.erase j (LAction.user (Action.BB_tal A m))

theorem authInv_later {A m : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : authInv A m tr1) :
    authInv A m tr2 := by
  have he := Trace.erase.mono tr1 tr2 hle
  refine ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, fun U hU => ?_, fun V hV hA => ?_⟩
  · obtain ⟨hk, j, hj⟩ := h.2.1 U hU
    exact ⟨fun k hkU => devKey_later hle (hk k hkU), j, actionAt_later he hj⟩
  · obtain ⟨j, hj⟩ := h.2.2 V hV hA
    exact ⟨j, actionAt_later he hj⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Out_S A B y => chanS A B y tr
    | .Sec A B y => chanS A B y tr
    | .In_S A B y => chanS A B y tr
    | .Out_A A m => authInv A m tr
    | .Auth A m => authInv A m tr
    | .In_A A m => authInv A m tr
    | .HK _ t x => x.Publishable tr ∨ (t = pub "b" ∧ devBallot x tr)
    | .Ltk X l => keyOf X l tr
    | .AgSt_D0 D x => D = pub "D1" ∧
        ∀ H S pkS sk, x = ⟪H, S, pkS, sk⟫ → H = pub "H1" ∧ pkS.Publishable tr ∧ devKey sk tr
    | .AgSt_A0 _ x => ∀ S BB pkS, x = ⟪S, BB, pkS⟫ → BB = pub "BB"
    | .AgSt_BB0 BB _ => BB = pub "BB"
    | .AgSt_S0 S x => S = pub "S" ∧ ∀ sk p, x = ⟪sk, p⟫ → sk.Publishable tr ∧
        ∀ k, p = pk(k) → devKey k tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f
    all_goals first
      | trivial
      | exact chanS_later hle h
      | exact authInv_later hle h
      | exact lift3 hle h
      | exact h
      | exact h.imp (Bytes.Publishable.mono_fast _ _ _ hle) (fun h => ⟨h.1, devBallot_later hle h.2⟩)
      | exact ⟨h.1, fun H S pkS sk hx => let ⟨a, b, c⟩ := h.2 H S pkS sk hx;
          ⟨a, Bytes.Publishable.mono_fast _ _ _ hle b, devKey_later hle c⟩⟩
      | exact ⟨h.1, fun sk p hx => ⟨Bytes.Publishable.mono_fast _ _ _ hle (h.2 sk p hx).1,
          fun k hk => devKey_later hle ((h.2 sk p hx).2 k hk)⟩⟩

/-- What the auditor's `A_1` step established, for its proof `z` of the votes. -/
def eligInv (A z : Bytes) (acts : List (LAction Action)) (tr : ProofTrace) : Prop :=
  ∀ p bp v pkS, z = verzkp(p, ⟪bp⟫, ⟪v⟫, pkS) →
    (∀ V, LAction.user (Action.Learn_A_Vs A ⟪pub "vs", V⟫) ∈ acts → V = v) ∧
    (∀ U, LAction.user (Action.Learn_A_spkDSG A ⟪pub "spkD", U⟫) ∈ acts →
      (∃ s, ActionAt tr.erase s (LAction.user (Action.Pseudonym (pub "H1") U))) ∧
      ∃ j, ActionAt tr.erase j (LAction.user (Action.BB_pskDs (pub "BB") ⟪pub "spkD", U⟫))) ∧
    votedBy bp tr.erase ∧
    ∃ j, ActionAt tr.erase j (LAction.user (Action.BB_tal (pub "BB") ⟪pub "vs", v⟫))

/-- A ballot under a device key, sent on with `Send(H, A, <'b', _>)`. -/
def ballotInv (b : Bytes) (tr : ProofTrace) : Prop :=
  ∃ m k, b = sg(m, k) ∧ fwd m tr.erase ∧ ∃ i, ActionAt tr.erase i (LAction.user (Action.SecretKeyD k))

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .SecretKeyD k => k.Invariant tr ∧ k.label tr = ltkLabel (pub "D1")
    | .VerifyA2 A z => eligInv A z acts tr
    | .Learn_S_ballot _ b => ballotInv b tr
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

theorem hpk (x : Bytes) : pk(x) = node "pk" [x] := app_free sig_known rfl (by decide)
theorem hsg (m k : Bytes) : sg(m, k) = node "sg" [m, k] := app_free sig_known rfl (by decide)

theorem pk_inj {a b : Bytes} (h : pk(a) = pk(b)) : a = b := by
  rw [hpk, hpk] at h; simpa using (node_inj h).2

theorem encp_inj {a b c d e f : Bytes} (h : encp(a, b, c) = encp(d, e, f)) :
    a = d ∧ b = e ∧ c = f := by
  rw [app_free sig_known rfl (by decide), app_free sig_known rfl (by decide)] at h; simpa using (node_inj h).2

theorem verzkp_inj {a b c d a' b' c' d' : Bytes}
    (h : verzkp(a, b, c, d) = verzkp(a', b', c', d')) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  rw [app_free sig_known rfl (by decide), app_free sig_known rfl (by decide)] at h; simpa using (node_inj h).2

theorem tuple2_inj {a b c d : Bytes} (h : ⟪a, b⟫ = ⟪c, d⟫) : a = c ∧ b = d := by
  have := tuple_inj sig_known rfl (by simp) h
  simpa using this

theorem tuple3_inj {a b c d e f : Bytes} (h : ⟪a, b, c⟫ = ⟪d, e, f⟫) :
    a = d ∧ b = e ∧ c = f := by
  have := tuple_inj sig_known rfl (by simp) h
  simpa using this

/-- A tagged message whose tag is not `t` is not `<t, x>`. -/
theorem tag_ne {s t : String} (h : s ≠ t) {x y : Bytes} : ⟪pub s, x⟫ ≠ ⟪pub t, y⟫ :=
  fun e => pub_ne h (tuple_head e)

/-- `authInv` of a publishable message with a tag other than `'spkD'` and `'vs'`. -/
theorem authInv_tag {A x : Bytes} {s : String} {tr : ProofTrace} (h1 : s ≠ "spkD") (h2 : s ≠ "vs")
    (hp : ⟪pub s, x⟫.Publishable tr) : authInv A ⟪pub s, x⟫ tr :=
  ⟨hp, fun _ hk => absurd hk (tag_ne h1), fun _ hv => absurd hv (tag_ne h2)⟩

/-- A value with the label `pub` is publishable. -/
theorem pub_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun _ _ c => c⟩

/-- **An encryption `encp(v, r, p)` is publishable** if its vote `v` and key `p` are. -/
theorem encp_pub {tr : ProofTrace} {v r p : Bytes} (hv : v.Publishable tr) (hr : r.Invariant tr)
    (hp : p.Publishable tr) : (node "encp" [v, r, p]).Publishable tr := by
  have hsh : shape "encp" [v, r, p] = .aenc v p := by
    rw [shape_role (ρ := .penc) (by decide) (by decide)]; rfl
  refine ⟨(node_Invariant _ _ _).2 ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact hv.1
    · exact hr
    · exact hp.1
  · rw [hsh]
    simp only [invExtra]
    refine ⟨?_, .inr hp⟩
    cases hk : pkKey? p with
    | some k =>
      have hpi := hp.1
      rw [pkKey?_some hk, node_Invariant] at hpi
      exact ⟨Bytes.wellFormed_of_invariant k tr (hpi.1 k (by simp)), .inr hv⟩
    | none => exact hv
  · rw [node_label]
    have : labelRule tr "encp" [v, r, p] (·.label tr) = Label.pub := by
      unfold labelRule
      rw [hsh]
      simp [destructors]
    rw [this]
    exact fun _ _ c => c

/-- With the encryption predicate `False`, a publishable `encp(v, r, p)` has a publishable `v`. -/
theorem encp_msg {tr : ProofTrace} {v r p : Bytes} (h : (node "encp" [v, r, p]).Publishable tr) :
    v.Publishable tr := by
  have hi := h.1
  rw [node_Invariant, shape_role (ρ := .penc) (by decide) (by decide)] at hi
  simp only [roleShape, invExtra] at hi
  have he := hi.2.1
  split at he
  · rcases he.2 with ⟨-, hf⟩ | hp
    · exact hf.elim
    · exact hp
  · exact he

/-- A device key is not publishable. -/
theorem devKey_not_pub {k : Bytes} {tr : ProofTrace} (hk : devKey k tr) (hp : k.Publishable tr) : False := by
  have hc := corrupt_of_canFlow hp.2
  rw [hk.1.2.1] at hc
  exact pub_ne (by decide) hc

/-- A publishable ballot under a device key: the signature predicate holds. -/
theorem dev_signed {k m : Bytes} {tr : ProofTrace} (hk : devKey k tr)
    (h : sg(m, k).Publishable tr) : votedBy m tr.erase ∧ fwd m tr.erase := by
  rw [hsg] at h
  rcases (recSig_inv (by decide) (by decide) h).2 with h' | h'
  · exact h'
  · exact (devKey_not_pub hk h').elim

/-- A device's ballot, sent with `Send(H, A, <'b', x>)`, is publishable. -/
theorem devBallot_pub {x H A : Bytes} {tr : ProofTrace} (hx : devBallot x tr) {j : Nat}
    (hj : ActionAt tr.erase j (LAction.user (Action.Send H A ⟪pub "b", x⟫))) : x.Publishable tr := by
  obtain ⟨m, k, rfl, hm, hk, hv⟩ := hx
  obtain ⟨i, hi⟩ := hk.2.1
  rw [hsg]
  exact recSig_publishable (by decide) (by decide) hm hk.1.1 (.inl ⟨hv, H, A, k, j, i, hj, hi⟩)

/-! ## The rules keep the invariant -/

theorem hfresh_ok : RuleInv H_Fresh (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, H_Fresh, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [H_Fresh]⟩⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  intro c hc
  simp only [H_Fresh, List.mem_singleton] at hc
  subst hc
  exact Or.inl (pub_label h0.1 h0.2.1)⟩

theorem hsendi_ok : RuleInv H_Send_I (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.t σ.x))) (by simp [H_Send_I])
  simp only [Prem.fact, stateInv_user] at h
  have h : σ.x.Publishable tr ∨ (σ.t = pub "b" ∧ devBallot σ.x tr) := h
  refine ⟨by simp [eventInv_mkInstance, H_Send_I, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [H_Send_I], ?_⟩⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  have hx : σ.x.Publishable tr' := by
    rcases h with h | ⟨ht, hb⟩
    · exact Bytes.Publishable.mono_fast _ _ _ hle h
    · have hs : ActionAt tr'.erase j (LAction.user (Action.Send σ.H σ.A ⟪σ.t, σ.x⟫)) :=
        hj _ (by simp [H_Send_I])
      rw [ht] at hs
      exact devBallot_pub (devBallot_later hle hb) hs
  intro o ho
  simp only [H_Send_I, List.mem_singleton] at ho
  subst ho
  exact tuple_pub (by simp) (by simp [isPub_publishable hwf.2.1 tr', hx])⟩

theorem hreceivei_ok : RuleInv H_Receive_I (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.In ⟪σ.t, σ.x⟫)) (by simp [H_Receive_I])
  simp only [Prem.fact, stateInv_In] at h
  have hx := tuple_args_publishable sig_known rfl h (by simp) σ.x (by simp)
  refine ⟨by simp [eventInv_mkInstance, H_Receive_I, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [H_Receive_I]⟩⟩
  intro c hc
  simp only [H_Receive_I, List.mem_singleton] at hc
  subst hc
  exact Or.inl (Bytes.Publishable.mono_fast _ _ _ hle hx)⟩

theorem hsends_ok : RuleInv H_Send_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.HK σ.H σ.t σ.x))) (by simp [H_Send_S])
  simp only [Prem.fact, stateInv_user] at h
  have h : σ.x.Publishable tr ∨ (σ.t = pub "b" ∧ devBallot σ.x tr) := h
  refine ⟨by simp [eventInv_mkInstance, H_Send_S, ActInv.inv], fun tr' hle _ hlog => ⟨?_, by simp [H_Send_S]⟩⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  intro c hc
  simp only [H_Send_S, List.mem_singleton] at hc
  subst hc
  rcases h with h | ⟨ht, hb⟩
  · exact .inl ⟨tuple_pub (by simp) (by simp [isPub_publishable hwf.2.1 tr', Bytes.Publishable.mono_fast _ _ _ hle h]),
      fun _ => ⟨j, hj _ (by simp [H_Send_S])⟩⟩
  · exact .inr ⟨σ.x, by rw [ht], devBallot_later hle hb⟩⟩

theorem hreceives_ok : RuleInv H_Receive_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.In_S σ.A σ.H ⟪σ.t, σ.x⟫))) (by simp [H_Receive_S])
  simp only [Prem.fact, stateInv_user] at h
  have h : chanS σ.A σ.H ⟪σ.t, σ.x⟫ tr := h
  refine ⟨by simp [eventInv_mkInstance, H_Receive_S, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [H_Receive_S]⟩⟩
  intro c hc
  simp only [H_Receive_S, List.mem_singleton] at hc
  subst hc
  rcases h with ⟨h, -⟩ | ⟨y, hy, hb⟩
  · exact Or.inl (Bytes.Publishable.mono_fast _ _ _ hle (tuple_args_publishable sig_known rfl h (by simp) σ.x (by simp)))
  · obtain ⟨ht, rfl⟩ := tuple2_inj hy
    exact Or.inr ⟨ht, devBallot_later hle hb⟩⟩

theorem hreceivea_ok : RuleInv H_Receive_A (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.In_A σ.A ⟪σ.t, σ.x⟫))) (by simp [H_Receive_A])
  simp only [Prem.fact, stateInv_user] at h
  have h : authInv σ.A ⟪σ.t, σ.x⟫ tr := h
  have hx := tuple_args_publishable sig_known rfl h.1 (by simp) σ.x (by simp)
  refine ⟨by simp [eventInv_mkInstance, H_Receive_A, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [H_Receive_A]⟩⟩
  intro c hc
  simp only [H_Receive_A, List.mem_singleton] at hc
  subst hc
  exact Or.inl (Bytes.Publishable.mono_fast _ _ _ hle hx)⟩

theorem hclaim_ok : RuleInv H_Claim (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, H_Claim, ActInv.inv], fun _ _ _ _ => ⟨by simp [H_Claim], by simp [H_Claim]⟩⟩⟩

theorem chanOutS_ok : RuleInv ChanOut_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_S σ.A σ.B σ.x))) (by simp [ChanOut_S])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_S, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanOut_S]⟩⟩
  intro c hc
  simp only [ChanOut_S, List.mem_singleton] at hc
  subst hc
  exact chanS_later hle h⟩

theorem chanInS_ok : RuleInv ChanIn_S (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Sec σ.A σ.B σ.x))) (by simp [ChanIn_S])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanIn_S, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_S]⟩⟩
  intro c hc
  simp only [ChanIn_S, List.mem_singleton] at hc
  subst hc
  exact chanS_later hle h⟩

theorem chanOutA_ok : RuleInv ChanOut_A (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.Out_A σ.A σ.x))) (by simp [ChanOut_A])
  simp only [Prem.fact, stateInv_user] at h
  have h : authInv σ.A σ.x tr := h
  refine ⟨by simp [eventInv_mkInstance, ChanOut_A, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h' := authInv_later hle h
  refine ⟨fun c hc => by simp only [ChanOut_A, List.mem_singleton] at hc; subst hc; exact h', ?_⟩
  intro o ho
  simp only [ChanOut_A, List.mem_singleton] at ho
  subst ho
  exact tuple_pub (by simp) (by simp [isPub_publishable hwf.1 tr', h'.1])⟩

theorem chanInA_ok : RuleInv ChanIn_A (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Auth σ.A σ.x))) (by simp [ChanIn_A])
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ChanIn_A, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [ChanIn_A]⟩⟩
  intro c hc
  simp only [ChanIn_A, List.mem_singleton] at hc
  subst hc
  exact authInv_later hle h⟩

theorem pki_ok : RuleInv publickeyinfrastructure (fun σ _ => (fun _ => ltkLabel σ.X, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, publickeyinfrastructure, ActInv.inv], fun tr' hle _ _ => ?_⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [publickeyinfrastructure, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h0
    · trivial
  · intro o ho
    simp only [publickeyinfrastructure, List.mem_singleton] at ho
    subst ho
    rw [hpk]
    exact pk_publishable h0.1⟩

theorem setup_ok : RuleInv Setup (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have hS := hprems (Prem.persistent (LFact.user (Fact.Ltk (pub "S") σ.skS))) (by simp [Setup])
  have hD := hprems (Prem.persistent (LFact.user (Fact.Ltk (pub "D1") σ.sskD1))) (by simp [Setup])
  simp only [Prem.fact, stateInv_user] at hS hD
  have hS : keyOf (pub "S") σ.skS tr := hS
  have hD : keyOf (pub "D1") σ.sskD1 tr := hD
  refine ⟨?_, fun tr' hle _ hlog => ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | trivial | exact ⟨hD.1, hD.2.1⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  have hS' := lift3 hle hS
  have hD' := lift3 hle hD
  have hdev : devKey σ.sskD1 tr' := ⟨hD', ⟨j, hj _ (by simp [Setup])⟩, ⟨j, hj _ (by simp [Setup])⟩⟩
  have hskS : σ.skS.Publishable tr' := ⟨hS'.1, by rw [hS'.2.1]; exact fun _ _ _ => rfl⟩
  have hpkS : pk(σ.skS).Publishable tr' := by rw [hpk]; exact pk_publishable hS'.1
  have hpkD : pk(σ.sskD1).Publishable tr' := by rw [hpk]; exact pk_publishable hD'.1
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact rfl
      | trivial
      | exact Or.inl (pub_publishable _ _)
      | exact Or.inl (isPub_publishable hwf.2.2 tr')
      | (refine ⟨rfl, fun H S pkS sk hx => ?_⟩
         obtain ⟨rfl, -, rfl, rfl⟩ := tuple4_inj hx
         exact ⟨rfl, hpkS, hdev⟩)
      | (intro S BB pkS hx; exact (tuple3_inj hx).2.1.symm)
      | (refine ⟨tuple_pub (by simp) (by simp [pub_publishable, hpkD]), fun U hU => ?_,
           fun _ hv => absurd hv (tag_ne (by decide))⟩
         obtain ⟨-, rfl⟩ := tuple2_inj hU
         exact ⟨fun k hk => by rw [← pk_inj hk]; exact hdev, j, hj _ (by simp [Setup])⟩)
      | (refine ⟨rfl, fun sk p hx => ?_⟩
         obtain ⟨rfl, rfl⟩ := tuple2_inj hx
         exact ⟨hskS, fun k hk => by rw [← pk_inj hk]; exact hdev⟩)
  · intro o ho
    simp [Setup] at ho⟩

theorem h1_ok : RuleInv H_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _
  refine ⟨by simp [eventInv_mkInstance, H_1, ActInv.inv], fun tr' _ _ hlog => ⟨?_, by simp [H_1]⟩⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  intro c hc
  simp only [H_1, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · trivial
  · exact .inl ⟨tuple_pub (by simp) (by simp [pub_publishable, isPub_publishable hwf.2.2.2 tr']),
      fun _ => ⟨j, hj _ (by simp [H_1])⟩⟩⟩

theorem d1_ok : RuleInv D_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_D0 σ.D ⟪σ.H, σ.S, σ.pkS, σ.sskD⟫))) (by simp [D_1])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_S σ.H σ.D ⟪pub "v", σ.v⟫))) (by simp [D_1])
  simp only [Prem.fact, stateInv_user] at h1 h2
  have h1 : σ.D = pub "D1" ∧ ∀ H S pkS sk, ⟪σ.H, σ.S, σ.pkS, σ.sskD⟫ = ⟪H, S, pkS, sk⟫ →
      H = pub "H1" ∧ pkS.Publishable tr ∧ devKey sk tr := h1
  have h2 : chanS σ.H σ.D ⟪pub "v", σ.v⟫ tr := h2
  obtain ⟨-, h1⟩ := h1
  obtain ⟨hH, hpkS, hdev⟩ := h1 σ.H σ.S σ.pkS σ.sskD rfl
  obtain ⟨hv, j, hsend⟩ : σ.v.Publishable tr ∧
      ∃ j, ActionAt tr.erase j (LAction.user (Action.Send σ.H σ.D ⟪pub "v", σ.v⟫)) := by
    rcases h2 with ⟨h2, hs⟩ | ⟨y, hy, -⟩
    · exact ⟨tuple_args_publishable sig_known rfl h2 (by simp) σ.v (by simp), hs hH⟩
    · exact absurd hy (tag_ne (by decide))
  rw [hH] at hsend
  refine ⟨by simp [eventInv_mkInstance, D_1, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [D_1]⟩⟩
  have hr := lift3 hle (hfr 0 (by decide))
  intro c hc
  simp only [D_1, List.mem_singleton] at hc
  subst hc
  refine Or.inr ⟨_, rfl, _, σ.sskD, rfl, ?_, devKey_later hle hdev,
    ⟨σ.v, _, σ.pkS, σ.D, j, rfl, actionAt_later (Trace.erase.mono _ _ hle) hsend⟩⟩
  rw [app_free (f := "encp") sig_known rfl (by decide)]
  exact encp_pub (Bytes.Publishable.mono_fast _ _ _ hle hv) hr.1 (Bytes.Publishable.mono_fast _ _ _ hle hpkS)⟩

theorem h2_ok : RuleInv H_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := hprems (Prem.linear (LFact.user (Fact.In_S σ.D σ.H ⟪pub "b", σ.b⟫))) (by simp [H_2])
  simp only [Prem.fact, stateInv_user] at h
  have h : chanS σ.D σ.H ⟪pub "b", σ.b⟫ tr := h
  refine ⟨by simp [eventInv_mkInstance, H_2, ActInv.inv], fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [H_2, List.mem_singleton] at hc
    subst hc
    trivial
  · obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
    intro o ho
    simp only [H_2, List.mem_singleton] at ho
    subst ho
    rcases h with ⟨h, -⟩ | ⟨y, hy, hb⟩
    · exact Bytes.Publishable.mono_fast _ _ _ hle h
    · obtain ⟨-, rfl⟩ := tuple2_inj hy
      have hs : ActionAt tr'.erase j (LAction.user (Action.Send σ.H σ.P ⟪pub "b", σ.b⟫)) :=
        hj _ (by simp [H_2])
      exact tuple_pub (by simp) (by simp [pub_publishable, devBallot_pub (devBallot_later hle hb) hs])⟩

theorem h3_ok : RuleInv H_3 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _
  exact ⟨by simp [eventInv_mkInstance, H_3, ActInv.inv], fun _ _ _ _ => ⟨by simp [H_3], by simp [H_3]⟩⟩⟩

theorem s1a_ok : RuleInv S_1a (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.AgSt_S0 σ.S ⟪σ.skS, pk(σ.sskDa)⟫))) (by simp [S_1a])
  have h2 := hprems (Prem.linear (LFact.In
    sg(encp(σ.va, σ.ra, pk(σ.skS)), σ.sskDa))) (by simp [S_1a])
  simp only [Prem.fact, stateInv_user] at h1
  simp only [Prem.fact, stateInv_In] at h2
  have h1 : σ.S = pub "S" ∧ ∀ sk p, ⟪σ.skS, pk(σ.sskDa)⟫ = ⟪sk, p⟫ →
      sk.Publishable tr ∧ ∀ k, p = pk(k) → devKey k tr := h1
  obtain ⟨hS, h1⟩ := h1
  obtain ⟨hsk, hk⟩ := h1 σ.skS _ rfl
  have hdev := hk σ.sskDa rfl
  obtain ⟨-, hfw⟩ := dev_signed hdev h2
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [S_1a]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [S_1a, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨_, σ.sskDa, rfl, hfw, hdev.2.1⟩
    · trivial
  have hsk' := Bytes.Publishable.mono_fast _ _ _ hle hsk
  have hb := Bytes.Publishable.mono_fast _ _ _ hle h2
  have he : encp(σ.va, σ.ra, pk(σ.skS)).Publishable tr' := by
    have hb' := hb
    rw [hsg] at hb'
    exact (recSig_inv (by decide) (by decide) hb').1
  have hva : σ.va.Publishable tr' := by
    have he' := he
    rw [app_free sig_known rfl (by decide)] at he'
    exact encp_msg he'
  have hz : zkp(⟪encp(σ.va, σ.ra, pk(σ.skS))⟫, ⟪σ.va⟫,
      σ.skS).Publishable tr' := by
    rw [app_free sig_known rfl (by decide)]
    refine node_publishable ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨tuple_pub (by simp) (by simp [he]), tuple_pub (by simp) (by simp [hva]), hsk'⟩
  intro c hc
  simp only [S_1a, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · trivial
  · exact authInv_tag (by decide) (by decide) (tuple_pub (by simp) (by simp [pub_publishable, hb]))
  · exact authInv_tag (by decide) (by decide) (tuple_pub (by simp) (by simp [pub_publishable, he]))
  · exact ⟨tuple_pub (by simp) (by simp [pub_publishable, hva]), fun _ hk => absurd hk (tag_ne (by decide)),
      fun _ _ hA => absurd (hS.symm.trans hA) (pub_ne (by decide))⟩
  · exact authInv_tag (by decide) (by decide) (tuple_pub (by simp) (by simp [pub_publishable, hz]))⟩

theorem bb_ok : RuleInv BB (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h0 := hprems (Prem.linear (LFact.user (Fact.AgSt_BB0 σ.BB ⟪σ.S, σ.spkDa⟫))) (by simp [BB])
  have h1 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "bs", σ.ba⟫))) (by simp [BB])
  have h2 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "bPrime", σ.bPrimea⟫))) (by simp [BB])
  have h3 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "vs", σ.va⟫))) (by simp [BB])
  have h4 := hprems (Prem.linear (LFact.user (Fact.In_A σ.S ⟪pub "zkp", σ.p⟫))) (by simp [BB])
  simp only [Prem.fact, stateInv_user] at h0 h1 h2 h3 h4
  have g1 : ⟪pub "bs", σ.ba⟫.Publishable tr := h1.1
  have g2 : ⟪pub "bPrime", σ.bPrimea⟫.Publishable tr := h2.1
  have g3 : ⟪pub "vs", σ.va⟫.Publishable tr := h3.1
  have g4 : ⟪pub "zkp", σ.p⟫.Publishable tr := h4.1
  have hBB : σ.BB = pub "BB" := h0
  refine ⟨by simp [eventInv_mkInstance, BB, ActInv.inv], fun tr' hle _ hlog => ⟨?_, by simp [BB]⟩⟩
  obtain ⟨j, hj⟩ := actionsAt_of_logged hlog
  intro c hc
  simp only [BB, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact authInv_tag (by decide) (by decide) (Bytes.Publishable.mono_fast _ _ _ hle g1)
  · exact authInv_tag (by decide) (by decide) (Bytes.Publishable.mono_fast _ _ _ hle g2)
  · exact ⟨Bytes.Publishable.mono_fast _ _ _ hle g3, fun _ hk => absurd hk (tag_ne (by decide)),
      fun _ _ _ => ⟨j, hj _ (by simp [BB])⟩⟩
  · exact authInv_tag (by decide) (by decide) (Bytes.Publishable.mono_fast _ _ _ hle g4)⟩

theorem a1_ok : RuleInv A_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h0 := hprems (Prem.linear (LFact.user (Fact.AgSt_A0 σ.A ⟪σ.S, σ.BB, σ.pkS⟫))) (by simp [A_1])
  have hb := hprems (Prem.linear (LFact.user (Fact.In_A σ.BB
    ⟪pub "bs", sg(σ.bPrimea, σ.sskDa)⟫))) (by simp [A_1])
  have hv := hprems (Prem.linear (LFact.user (Fact.In_A σ.BB ⟪pub "vs", σ.va⟫))) (by simp [A_1])
  have hk := hprems (Prem.linear (LFact.user (Fact.In_A σ.BB
    ⟪pub "spkD", pk(σ.sskDa)⟫))) (by simp [A_1])
  simp only [Prem.fact, stateInv_user] at h0 hb hv hk
  have h0 : ∀ S BB pkS, ⟪σ.S, σ.BB, σ.pkS⟫ = ⟪S, BB, pkS⟫ → BB = pub "BB" := h0
  have hb : authInv σ.BB ⟪pub "bs", sg(σ.bPrimea, σ.sskDa)⟫ tr := hb
  have hv : authInv σ.BB ⟪pub "vs", σ.va⟫ tr := hv
  have hk : authInv σ.BB ⟪pub "spkD", pk(σ.sskDa)⟫ tr := hk
  have hBB := h0 _ _ _ rfl
  obtain ⟨hdk, jp, hjp⟩ := hk.2.1 _ rfl
  have hdev := hdk σ.sskDa rfl
  obtain ⟨jt, hjt⟩ := hv.2.2 _ rfl hBB
  rw [hBB] at hjt
  have hsg' := tuple_args_publishable sig_known rfl hb.1 (by simp) sg(σ.bPrimea, σ.sskDa) (by simp)
  obtain ⟨hvote, hfw⟩ := dev_signed hdev hsg'
  refine ⟨?_, fun _ _ _ _ => ⟨by simp [A_1], by simp [A_1]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [A_1, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try trivial
  · intro p bp v pkS hz
    obtain ⟨-, h1, h2, -⟩ := verzkp_inj hz
    simp only [tuple] at h1 h2
    subst h1 h2
    refine ⟨fun V hV => ?_, fun U hU => ?_, hvote, jt, hjt⟩
    · simp only [A_1, List.map, List.mem_cons, LAction.user.injEq, reduceCtorEq, false_or, List.not_mem_nil,
        or_false, Action.Learn_A_Vs.injEq, true_and] at hV
      first | exact (tuple2_inj hV).2 | exact (tuple2_inj hV).2.symm
    · simp only [A_1, List.map, List.mem_cons, LAction.user.injEq, reduceCtorEq, false_or, List.not_mem_nil,
        or_false, Action.Learn_A_spkDSG.injEq, true_and] at hU
      have hU' : U = pk(σ.sskDa) := by
        first | exact (tuple2_inj hU).2 | exact (tuple2_inj hU).2.symm
      subst hU'
      exact ⟨hdev.2.2, jp, hjp⟩
  ⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, hfresh_ok⟩
  · exact ⟨_, hsendi_ok⟩
  · exact ⟨_, hreceivei_ok⟩
  · exact ⟨_, hsends_ok⟩
  · exact ⟨_, hreceives_ok⟩
  · exact ⟨_, hreceivea_ok⟩
  · exact ⟨_, hclaim_ok⟩
  · exact ⟨_, chanOutS_ok⟩
  · exact ⟨_, chanInS_ok⟩
  · exact ⟨_, chanOutA_ok⟩
  · exact ⟨_, chanInA_ok⟩
  · exact ⟨_, pki_ok⟩
  · exact ⟨_, setup_ok⟩
  · exact ⟨_, h1_ok⟩
  · exact ⟨_, d1_ok⟩
  · exact ⟨_, h2_ok⟩
  · exact ⟨_, s1a_ok⟩
  · exact ⟨_, bb_ok⟩
  · exact ⟨_, a1_ok⟩
  · exact ⟨_, h3_ok⟩

/-! ## The lemmas -/

section

variable {es : List (Entry Fact Action)}

theorem act_of_step {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) {a : Action} (ha : a ∈ r.actions σ (freshVec pre.length r.nFresh)) :
    ActionAt (build es) (pre.length + r.nFresh) (LAction.user a) :=
  (actionAt_build trace_disjoint es _ _).2 ⟨_, hstep.event, by
    simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq]; exact ⟨a, ha, rfl⟩⟩

/-- `SecretKeyD(k)` is logged by `Setup`, for its device key. -/
theorem skd_setup (hes : ReachableE rules es) {a : Nat} {k : Bytes}
    (h : ActionAt (build es) a (LAction.user (Action.SecretKeyD k))) :
    ∃ (pre : List (Entry Fact Action)) (σ : Setup.Vars) (hs : List Nat),
      StepAt rules es pre Setup σ hs ∧ a = pre.length + Setup.nFresh ∧ k = σ.sskD1 := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es a _).1 h
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [H_Fresh, H_Send_I, H_Receive_I, H_Send_S, H_Receive_S, H_Receive_A, H_Claim, ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, S_1a, BB, A_1, H_3] at hact; done)
  simp only [Setup, List.mem_cons, Action.SecretKeyD.injEq, reduceCtorEq, false_or, List.not_mem_nil,
    or_false] at hact
  exact ⟨pre, σ, hs, hstep, rfl, hact⟩

end

/-- **One device key** (`OneSetup`). -/
theorem skd_unique {tr : ExecTrace} (h : tr.Reachable transition) (hos : OneSetup tr) {a b : Nat}
    {k k' : Bytes} (ha : ActionAt tr a (LAction.user (Action.SecretKeyD k)))
    (hb : ActionAt tr b (LAction.user (Action.SecretKeyD k'))) : k = k' := by
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨p, σ, hs, hst, rfl, rfl⟩ := skd_setup hes ha
  obtain ⟨p', σ', hs', hst', rfl, rfl⟩ := skd_setup hes hb
  have e1 := act_of_step hst (a := Action.Setup) (by simp [Setup])
  have e2 := act_of_step hst' (a := Action.Setup) (by simp [Setup])
  have hl := hos _ _ ⟨e1, e2⟩
  have h1 := hst.event
  have h2 := hst'.event
  rw [← hl, h1] at h2
  simp only [Option.some.injEq, Entry.ev.injEq] at h2
  have hm : LAction.user (Action.SecretKeyD σ.sskD1) ∈ (Setup.instAt σ' hs' p'.length).actions := by
    rw [← h2]; simp [Rule.instAt, mkInstance, Setup]
  simpa [Rule.instAt, mkInstance, Setup] using hm

/-- **`secretSskD`**, proven with Bob DyLean's methodology: a known device key has a corrupt
    label, `ltkLabel 'D1'`, so `'D1' = 'S'`. -/
theorem secretSskD_proof : secretSskD := by
  intro tr h _ _ sskD i hi ⟨j, hj⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, -, -, hki, hkl⟩ := act_inv hinv hi
  obtain ⟨hkj, hc⟩ := known_corrupt hinv hj
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hkj),
    ← label_trP (Bytes.wellFormed_of_invariant _ _ hki), hkl] at hc
  exact pub_ne (by decide) hc

/-- **`EligVerif`**, proven with Bob DyLean's methodology: the auditor's step read the ballot
    `sg(encp(xa, ra, pk(sk)), sskDa)` under the board's device key; it is publishable, so it encrypts
    the vote `<'v', xa>` that the voter sent, which the `BB` step tallied. -/
theorem EligVerif_proof : EligVerif := by
  intro tr h _ _ A a spkD votes sk xa ra ⟨hspk, hv, hver⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, hri, -, hel⟩ := act_inv hinv hver
  obtain ⟨hV, hU, ⟨v, r, p, D, j, he, hj⟩, jt, hjt⟩ := hel _ _ _ _ rfl
  obtain ⟨ri1, hri1, hm1⟩ := hv
  obtain ⟨ri2, hri2, hm2⟩ := hspk
  obtain rfl := eventLoggedAt_unique hri hri1
  obtain rfl := eventLoggedAt_unique hri hri2
  have hvx := hV _ hm1
  obtain ⟨⟨s, hs⟩, jp, hjp⟩ := hU _ hm2
  have hxv := (encp_inj he).1
  subst hvx
  rw [Trace.erase_prefix] at hjt hjp hs hj
  refine ⟨jt, pub "BB", pub "H1", j, D, jp, s, (actionAt_prefix hjt).2, (actionAt_prefix hjp).2, ?_,
    (actionAt_prefix hs).2⟩
  rw [hxv]
  exact (actionAt_prefix hj).2

/-- **`ballotsFromVoters_HE`**, proven with Bob DyLean's methodology: the ballot is publishable
    and under the device key, so a human sent it on with `Send(H, A, <'b', b>)` (the device key is
    unique, `OneSetup`). -/
theorem ballotsFromVoters_HE_proof : ballotsFromVoters_HE := by
  intro tr h _ hres S b i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules rules_ok tr h
  obtain ⟨ri, -, -, m, k, rfl, ⟨H, A, k', j, i', hs, hk'⟩, i0, hk⟩ := act_inv hinv hi
  rw [Trace.erase_prefix] at hs hk' hk
  obtain rfl := skd_unique h hres.1 (actionAt_prefix hk).2 (actionAt_prefix hk').2
  exact .inr ⟨H, j, A, (actionAt_prefix hs).2⟩

end aletheaD_vot_HE_ShHh

