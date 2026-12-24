/-
  Design document §14 item 38 (D204): the proof of `Distribution/examples/related_work/YubiSecure_KS_STM12/Yubikey_and_YubiHSM_multiset/YubikeyHSMMultisetProofs.lean` ported to
  `examples/csf26-ac/multiset-UD/YubiSecure_KS_STM12/Yubikey_and_YubiHSM_multiset.spthy`, the copy whose multiset union is the user-defined AC symbol `add`
  (`add/2 [AC]`, element destructor `unionUD`). `x + y`, `mkUnion`, `unionArgs` and `UGood` become
  `add(x, y)`, `mkUnionN "add"`, `unionArgsN "add"` and `UGoodN "add"` (`TamarinDyLean/ProtocolProofs/ACMultiset.lean`:
  `add` is normalised as the builtin union), and Tamarin printed the copy's statements with their
  conjunctions nested to the left and some AC arguments in another order. Made by
  `scripts/port_ac_multiset.py` and adapted by hand. The original's description follows.
-/
/-
  Design document §16 (D70, D71): `transitivity`, `slightly_weaker_invariant`, `no_replay` and
  `Login_invalidates_smaller_counters` of
  `examples/related_work/YubiSecure_KS_STM12/Yubikey_and_YubiHSM_multiset.spthy`, without hypotheses.

  The server's counter `S_Counter(pid, otc)` of a Yubikey `pid` forms a single chain of linear facts
  from the `BuyANewYubikey` step of the fresh `pid` (`no_overlap`), and each login replaces the
  counter `otc` by `tc` with `Smaller(otc, tc)`, which the restriction `smaller` makes `otc + z`. So a
  later login of `pid` holds a larger counter (`grows`): the union of the earlier one with a normal
  form. Multiset unions of normal forms are associative (`assoc`), and a union with a further
  element has more elements (`no_absorb`), so no counter repeats.
-/
import Distribution.examples.csf26_ac.multiset_UD.YubiSecure_KS_STM12.Yubikey_and_YubiHSM_multiset.Theory
import TamarinDyLean.ProtocolProofs.Multiset
import TamarinDyLean.ProtocolProofs.ACMultiset
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace Yubikey_and_YubiHSM_multiset

#tamarin_disjointness

/-! ## Multisets -/

theorem app_union (args : List Bytes) : app sig "add" args = mkUnionN "add" args :=
  app_acN sig_multiset sig_dh sig_xor sig_ac rfl (by decide) args

theorem union_arity : (sig.funs.filter (fun s => s.name == "add")).all (fun s => s.arity == 2) = true := by
  decide

theorem sig_union_arity (n : Nat) (h : sig.hasSym "add" n = true) : 2 ≤ n := by
  unfold Semantics.Signature.hasSym at h
  obtain ⟨s, hs, hsn⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at hsn
  have := List.all_eq_true.1 union_arity s (List.mem_filter.2 ⟨hs, by simp [hsn.1]⟩)
  simp only [beq_iff_eq] at this
  omega

theorem rhs_simple : sig.rules.all (fun r => rhsSimpleN "add" r.rhs) = true := by decide

theorem ugood {b : Bytes} (h : IsNormal sig b) : UGoodN "add" b :=
  normal_ugoodN bytes_disjoint sig_multiset sig_dh sig_xor sig_ac rfl (by decide) sig_union_arity rhs_simple (by decide) h

theorem union_normal {x y : Bytes} (hx : IsNormal sig x) (hy : IsNormal sig y) :
    IsNormal sig add(x, y) :=
  .app "add" [x, y] (by simp only [List.length_cons, List.length_nil]; decide) (by simp [hx, hy])

theorem args_pos {b : Bytes} (h : UGoodN "add" b) : 1 ≤ ((unionArgsN "add") b).length := by
  rcases h.unionArgs_cases with he | ⟨hl, -⟩
  · rw [he]; simp
  · omega

/-- The elements of a union of two good values. -/
theorem union_args {x y : Bytes} (hx : UGoodN "add" x) (hy : UGoodN "add" y) :
    ((unionArgsN "add") ((mkUnionN "add") [x, y])).Perm ((unionArgsN "add") x ++ (unionArgsN "add") y) := by
  have hl : 2 ≤ ((unionArgsN "add") x).length + ((unionArgsN "add") y).length := by
    have := args_pos hx; have := args_pos hy; omega
  have hp := List.mergeSort_perm ((unionArgsN "add") x ++ (unionArgsN "add") y) (fun a b => compare a b != .gt)
  unfold mkUnionN
  have hf : [x, y].flatMap (unionArgsN "add") = (unionArgsN "add") x ++ (unionArgsN "add") y := by simp
  rw [hf]
  generalize ((unionArgsN "add") x ++ (unionArgsN "add") y).mergeSort (fun a b => compare a b != .gt) = s at hp
  rcases s with _ | ⟨w, _ | ⟨w', rest⟩⟩
  · have := hp.length_eq; simp only [List.length_append, List.length_nil] at this; omega
  · have := hp.length_eq; simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
  · show ((unionArgsN "add") (node "add" (w :: w' :: rest))).Perm _
    rw [unionArgsN_self]; exact hp

theorem mkUnionN_flat {l1 l2 : List Bytes} (h : (l1.flatMap (unionArgsN "add")).Perm (l2.flatMap (unionArgsN "add"))) :
    (mkUnionN "add") l1 = (mkUnionN "add") l2 := by
  unfold mkUnionN
  rw [mergeSort_perm_eq h]

/-- **Unions of good values are associative.** -/
theorem assoc {a b c : Bytes} (ha : UGoodN "add" a) (hb : UGoodN "add" b) (hc : UGoodN "add" c) :
    (mkUnionN "add") [(mkUnionN "add") [a, b], c] = (mkUnionN "add") [a, (mkUnionN "add") [b, c]] := by
  apply mkUnionN_flat
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  refine ((union_args ha hb).append_right ((unionArgsN "add") c)).trans ?_
  rw [List.append_assoc]
  exact ((union_args hb hc).append_left ((unionArgsN "add") a)).symm

/-- **A union with a further value is not the value.** -/
theorem no_absorb {x z : Bytes} (hx : UGoodN "add" x) (hz : UGoodN "add" z) (h : (mkUnionN "add") [x, z] = x) : False := by
  have e := congrArg (fun b => ((unionArgsN "add") b).length) h
  rw [(union_args hx hz).length_eq, List.length_append] at e
  have := args_pos hz
  omega

/-- `x` is `y` or a part of it. -/
def Le (x y : Bytes) : Prop := x = y ∨ ∃ z, IsNormal sig z ∧ add(x, z) = y

theorem le_union {x y y' z : Bytes} (hx : IsNormal sig x) (hz : IsNormal sig z) (hle : Le x y)
    (h : add(y, z) = y') : ∃ z', IsNormal sig z' ∧ add(x, z') = y' := by
  rcases hle with rfl | ⟨w, hw, rfl⟩
  · exact ⟨z, hz, h⟩
  · refine ⟨add(w, z), union_normal hw hz, ?_⟩
    rw [← h]
    simp only [app_union]
    exact (assoc (ugood hx) (ugood hw) (ugood hz)).symm

/-! ## Origins -/

section

variable {es : List (Entry Fact Action)}

theorem act_of_step {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) {a : Action} (ha : a ∈ r.actions σ (freshVec pre.length r.nFresh)) :
    ActionAt (build es) (pre.length + r.nFresh) (LAction.user a) :=
  (actionAt_build trace_disjoint es _ _).2 ⟨_, hstep.event, by
    simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq]; exact ⟨a, ha, rfl⟩⟩

theorem act_in_inst {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) {a : Action}
    (h : ActionAt (build es) (pre.length + r.nFresh) (LAction.user a)) :
    a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  obtain ⟨ri, hri, hm⟩ := (actionAt_build trace_disjoint es _ _).1 h
  rw [hstep.event] at hri
  simp only [Option.some.injEq, Entry.ev.injEq] at hri
  subst hri
  simp only [Rule.instAt, mkInstance, List.mem_map, LAction.user.injEq] at hm
  obtain ⟨b, hb, rfl⟩ := hm
  exact hb

theorem step_of (hes : ReachableE rules es) {j : Nat} {a : Action}
    (hj : ActionAt (build es) j (LAction.user a)) :
    ∃ pre r σ hs, StepAt rules es pre r σ hs ∧ j = pre.length + r.nFresh ∧
      a ∈ r.actions σ (freshVec pre.length r.nFresh) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build trace_disjoint es j _).1 hj
  obtain ⟨pre, r, σ, hs, hstep, hj, -, hact⟩ := user_action_origin hes hri hmem
  exact ⟨pre, r, σ, hs, hstep, hj, hact⟩

theorem ne_ev {r : Rule Fact Action} {pre : List (Entry Fact Action)} {σ : r.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre r σ hs) {u : Nat} {f : LFact Fact} (hu : es[u]? = some (Entry.st f)) :
    u ≠ pre.length + r.nFresh := by
  intro h; rw [h, hstep.event] at hu; cases hu

/-- A login step's state: the stored `Server` fact it consumes. -/
theorem srv_prem {pre : List (Entry Fact Action)} {σ : Server_ReceiveOTP_NewSession.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre Server_ReceiveOTP_NewSession σ hs) :
    ∃ u, es[u]? = some (.st (.user (Fact.S_Counter σ.pid σ.otc))) ∧
      (Server_ReceiveOTP_NewSession.instAt σ hs pre.length).linear[1]? = some u ∧ u < pre.length := by
  have hln : hs.length = 5 := by have := hstep.checks.1; simpa [Server_ReceiveOTP_NewSession] using this
  match hs, hln with
  | [u0, u1, u2, u, u4], _ =>
    obtain ⟨hlt, hf⟩ := hstep.prem _ (List.getElem_mem (n := 3) (by simp [Server_ReceiveOTP_NewSession]))
    simp only [Server_ReceiveOTP_NewSession, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      List.getElem_cons_succ, Prem.fact] at hf hlt
    exact ⟨u, hf, by simp [Rule.instAt, mkInstance, Server_ReceiveOTP_NewSession, Prem.isLinear], hlt⟩

/-- A login step's counters: `tc` is `otc + z` (restriction `smaller`). -/
theorem srv_smaller (hsm : smaller (build es)) {pre : List (Entry Fact Action)}
    {σ : Server_ReceiveOTP_NewSession.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre Server_ReceiveOTP_NewSession σ hs) :
    ∃ z, IsNormal sig z ∧ add(σ.otc, z) = σ.tc := by
  have hw := hstep.wf
  simp only [Server_ReceiveOTP_NewSession] at hw
  exact hsm _ _ hw.2.2.2.2.2.2.2.2 _ (act_of_step hstep (a := Action.Smaller σ.otc σ.tc) (by simp [Server_ReceiveOTP_NewSession]))

theorem srv_tc {pre : List (Entry Fact Action)} {σ : Server_ReceiveOTP_NewSession.Vars} {hs : List Nat}
    (hstep : StepAt rules es pre Server_ReceiveOTP_NewSession σ hs) : IsNormal sig σ.tc := by
  have hw := hstep.wf
  simp only [Server_ReceiveOTP_NewSession] at hw
  exact hw.2.2.2.1

/-- **Every server state comes from the purchase of its fresh Yubikey**, earlier. -/
theorem srv_root (hes : ReachableE rules es) : ∀ t : Nat, ∀ {pid v : Bytes},
    es[t]? = some (.st (.user (Fact.S_Counter pid v))) →
    ∃ (q : List (Entry Fact Action)) (σq : BuyANewYubikey.Vars) (hsq : List Nat),
      StepAt rules es q BuyANewYubikey σq hsq ∧ pid = freshValue (q.length + 1) 32 ∧ q.length + 7 ≤ t := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro pid v ht
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [isendHSM, irecvHSM, read_AEAD, write_AEAD, HSMInit, YSM_AEAD_RANDOM_GENERATE, YSM_AEAD_GENERATE, YSM_AES_ESC_BLOCK_ENCRYPT, YSM_AEAD_YUBIKEY_OTP_DECODE, BuyANewYubikey, Yubikey_Plugin, Yubikey_PressButton, Server_ReceiveOTP_NewSession] at hm; done)
  · simp only [BuyANewYubikey, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 3, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.S_Counter.injEq] at hf
      refine ⟨pre, σ, hs, hstep, ?_, by simp only [BuyANewYubikey]; omega⟩
      (rw [← hf.1]; try dsimp only [BuyANewYubikey.k2, BuyANewYubikey.pid, BuyANewYubikey.sid]; rw [freshVec_get pre.length 3 1 (by decide)])
    | 0, _ | 1, _ | 2, _ | 4, _ | 5, _ => simp at hf
  · simp only [Server_ReceiveOTP_NewSession, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.S_Counter.injEq] at hf
      obtain ⟨u, hu, -, hult⟩ := srv_prem hstep
      obtain ⟨q, σq, hsq, hq, hqs, hqlt⟩ := ih u (by simp only [Server_ReceiveOTP_NewSession]; omega) hu
      exact ⟨q, σq, hsq, hq, hf.1 ▸ hqs, by simp only [Server_ReceiveOTP_NewSession]; omega⟩

/-- **One chain per Yubikey**: no stored `S_Counter(pid, _)` lies between a state of `pid` and the
    login step that consumes it. -/
theorem no_overlap (hes : ReachableE rules es) (hl : LinearE es) : ∀ t : Nat, ∀ {pid v : Bytes},
    es[t]? = some (.st (.user (Fact.S_Counter pid v))) →
    ∀ {p : List (Entry Fact Action)} {σ : Server_ReceiveOTP_NewSession.Vars} {hs : List Nat} {u : Nat},
      StepAt rules es p Server_ReceiveOTP_NewSession σ hs →
      (Server_ReceiveOTP_NewSession.instAt σ hs p.length).linear[1]? = some u →
      σ.pid = pid → u < t → t < p.length → False := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro pid v ht p σ hs u hst hlu hss hut htp
  obtain ⟨u', hu', hlu', -⟩ := srv_prem hst
  obtain rfl : u' = u := by rw [hlu] at hlu'; exact (Option.some.inj hlu').symm
  have h0 : Server_ReceiveOTP_NewSession.nFresh = 0 := rfl
  obtain ⟨pre, r, σ', hs', c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [isendHSM, irecvHSM, read_AEAD, write_AEAD, HSMInit, YSM_AEAD_RANDOM_GENERATE, YSM_AEAD_GENERATE, YSM_AES_ESC_BLOCK_ENCRYPT, YSM_AEAD_YUBIKEY_OTP_DECODE, BuyANewYubikey, Yubikey_Plugin, Yubikey_PressButton, Server_ReceiveOTP_NewSession] at hm; done)
  · simp only [BuyANewYubikey, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 3, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.S_Counter.injEq] at hf
      obtain ⟨q, σq, hsq, hq, hqs, hqlt⟩ := srv_root hes u' hu'
      have e : freshValue (q.length + 1) 32 = freshValue (pre.length + 1) 32 := by
        (rw [← hqs, hss, ← hf.1]; try dsimp only [BuyANewYubikey.k2, BuyANewYubikey.pid, BuyANewYubikey.sid]; rw [freshVec_get pre.length 3 1 (by decide)])
      have := (freshValue_inj₂ e).1
      simp only [BuyANewYubikey] at hut
      omega
    | 0, _ | 1, _ | 2, _ | 4, _ | 5, _ => simp at hf
  · simp only [Server_ReceiveOTP_NewSession, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.S_Counter.injEq] at hf
      obtain ⟨w, hw, hlw, hwlt⟩ := srv_prem hstep
      have hne := ne_ev hstep hu'
      rcases Nat.lt_trichotomy w u' with hwu | rfl | huw
      · exact ih u' (by omega) hu' hstep hlw (hf.1.trans hss.symm) hwu (by omega)
      · have := (hl _ _ 1 1 _ _ _ hst.event hstep.event hlu hlw).1
        simp only [Server_ReceiveOTP_NewSession] at this
        omega
      · exact ih w (by omega) hw hst hlu (hss.trans hf.1.symm) huw (by omega)

/-- **Counters grow**: a login of `pid` before a stored `S_Counter(pid, v)` left a part of `v`. -/
theorem grows (hes : ReachableE rules es) (hl : LinearE es) (hsm : smaller (build es)) :
    ∀ t : Nat, ∀ {pid v : Bytes}, es[t]? = some (.st (.user (Fact.S_Counter pid v))) →
    ∀ {p : List (Entry Fact Action)} {σ : Server_ReceiveOTP_NewSession.Vars} {hs : List Nat},
      StepAt rules es p Server_ReceiveOTP_NewSession σ hs → σ.pid = pid → p.length < t → Le σ.tc v := by
  intro t
  induction t using Nat.strongRecOn with
  | _ t ih =>
  intro pid v ht p σ hs hst hss hpt
  obtain ⟨u, hu, hlu, hult⟩ := srv_prem hst
  have h0 : Server_ReceiveOTP_NewSession.nFresh = 0 := rfl
  obtain ⟨pre, r, σ', hs', c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [isendHSM, irecvHSM, read_AEAD, write_AEAD, HSMInit, YSM_AEAD_RANDOM_GENERATE, YSM_AEAD_GENERATE, YSM_AES_ESC_BLOCK_ENCRYPT, YSM_AEAD_YUBIKEY_OTP_DECODE, BuyANewYubikey, Yubikey_Plugin, Yubikey_PressButton, Server_ReceiveOTP_NewSession] at hm; done)
  · simp only [BuyANewYubikey, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 3, _ =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Fact.S_Counter.injEq] at hf
      obtain ⟨q, σq, hsq, hq, hqs, hqlt⟩ := srv_root hes u hu
      have e : freshValue (q.length + 1) 32 = freshValue (pre.length + 1) 32 := by
        (rw [← hqs, hss, ← hf.1]; try dsimp only [BuyANewYubikey.k2, BuyANewYubikey.pid, BuyANewYubikey.sid]; rw [freshVec_get pre.length 3 1 (by decide)])
      have := (freshValue_inj₂ e).1
      simp only [BuyANewYubikey] at hpt
      exfalso
      omega
    | 0, _ | 1, _ | 2, _ | 4, _ | 5, _ => simp at hf
  · simp only [Server_ReceiveOTP_NewSession, List.length_cons, List.length_nil] at hc hf
    match c, hc with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.S_Counter.injEq] at hf
      obtain ⟨w, hw, hlw, hwlt⟩ := srv_prem hstep
      have hs's : σ'.pid = pid := hf.1
      simp only [Server_ReceiveOTP_NewSession] at hpt
      rcases Nat.lt_or_ge p.length pre.length with hlt | hge
      · rcases Nat.lt_trichotomy u w with huw | rfl | hwu
        · rcases Nat.lt_or_ge p.length w with hpw | hwp
          · have hle := ih w (by omega) hw hst (hss.trans hs's.symm) hpw
            obtain ⟨z, hz, hz'⟩ := srv_smaller hsm hstep
            rw [← hf.2]
            obtain ⟨z', hz'n, e⟩ := le_union (srv_tc hst) hz hle hz'
            exact .inr ⟨z', hz'n, e⟩
          · exfalso
            have hne := ne_ev hst hw
            exact no_overlap hes hl w hw hst hlu (hss.trans hs's.symm) huw (by omega)
        · exfalso
          have := (hl _ _ 1 1 _ _ _ hst.event hstep.event hlu hlw).1
          simp only [Server_ReceiveOTP_NewSession] at this
          omega
        · exfalso
          exact no_overlap hes hl u hu hstep hlw (hs's.trans hss.symm) hwu (by omega)
      · have hp : p.length = pre.length := by omega
        have e := hst.conc_eq hstep hp 0 (by simp [Server_ReceiveOTP_NewSession])
          (by simp [Server_ReceiveOTP_NewSession])
        simp only [Server_ReceiveOTP_NewSession, List.getElem_cons_zero, Fact.S_Counter.injEq] at e
        exact .inl (e.2.trans hf.2)

/-- **The core of the invariant**: of two logins of `pid`, the later holds a larger counter. -/
theorem later_larger (hes : ReachableE rules es) (hl : LinearE es) (hsm : smaller (build es))
    {p1 p2 : List (Entry Fact Action)} {σ1 σ2 : Server_ReceiveOTP_NewSession.Vars} {hs1 hs2 : List Nat}
    (h1 : StepAt rules es p1 Server_ReceiveOTP_NewSession σ1 hs1)
    (h2 : StepAt rules es p2 Server_ReceiveOTP_NewSession σ2 hs2) (hpid : σ1.pid = σ2.pid)
    (hlt : p1.length < p2.length) : ∃ z, IsNormal sig z ∧ add(σ1.tc, z) = σ2.tc := by
  have h0 : Server_ReceiveOTP_NewSession.nFresh = 0 := rfl
  obtain ⟨u1, hu1, hlu1, hu1lt⟩ := srv_prem h1
  obtain ⟨u2, hu2, hlu2, hu2lt⟩ := srv_prem h2
  rcases Nat.lt_or_ge p1.length u2 with hlt' | hge
  · have hle := grows hes hl hsm u2 hu2 h1 hpid hlt'
    obtain ⟨z, hz, e⟩ := srv_smaller hsm h2
    exact le_union (srv_tc h1) hz hle e
  · exfalso
    have hne := ne_ev h1 hu2
    rcases Nat.lt_trichotomy u1 u2 with h12 | rfl | h21
    · exact no_overlap hes hl u2 hu2 h1 hlu1 hpid h12 (by omega)
    · have := (hl _ _ 1 1 _ _ _ h1.event h2.event hlu1 hlu2).1
      simp only [Server_ReceiveOTP_NewSession] at this
      omega
    · exact no_overlap hes hl u1 hu1 h2 hlu2 hpid.symm h21 (by omega)

end

/-! ## The lemmas -/

theorem transitivity_proof : transitivity := by
  rintro tr h - ⟨hsm, -, -⟩ t1 t2 a ha b c ⟨h1, h2⟩
  obtain ⟨z1, hz1, e1⟩ := hsm t1 a ha b h1
  have hb : IsNormal sig b := by rw [← e1]; exact union_normal ha hz1
  obtain ⟨z2, hz2, e2⟩ := hsm t2 b hb c h2
  refine ⟨add(z1, z2), union_normal hz1 hz2, ?_⟩
  rw [← e2, ← e1]
  simp only [app_union]
  exact (assoc (ugood ha) (ugood hz1) (ugood hz2)).symm

theorem slightly_weaker_invariant_proof : slightly_weaker_invariant := by
  rintro tr h hlin ⟨hsm, -, -⟩ pid otc1 tc1 - otc2 tc2 t1 t2 ⟨h1, h2⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  rcases Nat.lt_trichotomy t1 t2 with h12 | rfl | h21
  · refine .inl (.inl ⟨h12, ?_⟩)
    obtain ⟨p1, r1, σ1, hs1, hst1, rfl, hm1⟩ := step_of hes h1
    rcases mem_rules hst1.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [isendHSM, irecvHSM, read_AEAD, write_AEAD, HSMInit, YSM_AEAD_RANDOM_GENERATE, YSM_AEAD_GENERATE, YSM_AES_ESC_BLOCK_ENCRYPT, YSM_AEAD_YUBIKEY_OTP_DECODE, BuyANewYubikey, Yubikey_Plugin, Yubikey_PressButton, Server_ReceiveOTP_NewSession] at hm1; done)
    simp only [Server_ReceiveOTP_NewSession, List.mem_cons, List.not_mem_nil, or_false, Action.LoginCounter.injEq,
      reduceCtorEq, false_or] at hm1
    obtain ⟨p2, r2, σ2, hs2, hst2, rfl, hm2⟩ := step_of hes h2
    rcases mem_rules hst2.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [isendHSM, irecvHSM, read_AEAD, write_AEAD, HSMInit, YSM_AEAD_RANDOM_GENERATE, YSM_AEAD_GENERATE, YSM_AES_ESC_BLOCK_ENCRYPT, YSM_AEAD_YUBIKEY_OTP_DECODE, BuyANewYubikey, Yubikey_Plugin, Yubikey_PressButton, Server_ReceiveOTP_NewSession] at hm2; done)
    simp only [Server_ReceiveOTP_NewSession, List.mem_cons, List.not_mem_nil, or_false, Action.LoginCounter.injEq,
      reduceCtorEq, false_or] at hm2
    simp only [Server_ReceiveOTP_NewSession] at h12
    rw [hm1.2.2, hm2.2.2]
    obtain ⟨z, hz, e⟩ := later_larger hes hl hsm hst1 hst2 (hm1.1.symm.trans hm2.1) (by omega)
    exact ⟨z, hz, e.symm⟩
  · exact .inr rfl
  · exact .inl (.inr h21)

/-- The login steps of two `LoginCounter` actions. -/
theorem login_steps {es : List (Entry Fact Action)} (hes : ReachableE rules es) {pid otc tc : Bytes} {t : Nat}
    (h : ActionAt (build es) t (LAction.user (Action.LoginCounter pid otc tc))) :
    ∃ (p : List (Entry Fact Action)) (σ : Server_ReceiveOTP_NewSession.Vars) (hs : List Nat),
      StepAt rules es p Server_ReceiveOTP_NewSession σ hs ∧ t = p.length ∧ pid = σ.pid ∧ tc = σ.tc := by
  obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of hes h
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [isendHSM, irecvHSM, read_AEAD, write_AEAD, HSMInit, YSM_AEAD_RANDOM_GENERATE, YSM_AEAD_GENERATE, YSM_AES_ESC_BLOCK_ENCRYPT, YSM_AEAD_YUBIKEY_OTP_DECODE, BuyANewYubikey, Yubikey_Plugin, Yubikey_PressButton, Server_ReceiveOTP_NewSession] at hm; done)
  simp only [Server_ReceiveOTP_NewSession, List.mem_cons, List.not_mem_nil, or_false, Action.LoginCounter.injEq,
    reduceCtorEq, false_or] at hm
  exact ⟨p, σ, hs, hst, by simp [Server_ReceiveOTP_NewSession], hm.1, hm.2.2⟩

theorem no_replay_proof : no_replay := by
  rintro tr h hlin ⟨hsm, -, -⟩ ⟨i, j, pid, sid, x, otp1, otp2, ⟨hi, hj⟩, hne⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  have hlog : ∀ {t : Nat} {otp : Bytes}, ActionAt (build es) t (LAction.user (Action.Login pid sid x otp)) →
      ∃ (p : List (Entry Fact Action)) (σ : Server_ReceiveOTP_NewSession.Vars) (hs : List Nat),
        StepAt rules es p Server_ReceiveOTP_NewSession σ hs ∧ t = p.length ∧ pid = σ.pid ∧ x = σ.tc := by
    intro t otp ht
    obtain ⟨p, r, σ, hs, hst, rfl, hm⟩ := step_of hes ht
    rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [isendHSM, irecvHSM, read_AEAD, write_AEAD, HSMInit, YSM_AEAD_RANDOM_GENERATE, YSM_AEAD_GENERATE, YSM_AES_ESC_BLOCK_ENCRYPT, YSM_AEAD_YUBIKEY_OTP_DECODE, BuyANewYubikey, Yubikey_Plugin, Yubikey_PressButton, Server_ReceiveOTP_NewSession] at hm; done)
    simp only [Server_ReceiveOTP_NewSession, List.mem_cons, List.not_mem_nil, or_false, Action.Login.injEq,
      reduceCtorEq, false_or] at hm
    exact ⟨p, σ, hs, hst, by simp [Server_ReceiveOTP_NewSession], hm.1, hm.2.2.1⟩
  obtain ⟨pi, σi, hsi, hsti, rfl, hpi, hxi⟩ := hlog hi
  obtain ⟨pj, σj, hsj, hstj, rfl, hpj, hxj⟩ := hlog hj
  rcases Nat.lt_or_ge pi.length pj.length with hlt | hge
  · obtain ⟨z, hz, e⟩ := later_larger hes hl hsm hsti hstj (hpi.symm.trans hpj) hlt
    rw [← hxi, ← hxj, app_union] at e
    exact no_absorb (ugood (by rw [hxi]; exact srv_tc hsti)) (ugood hz) e
  · have hlt : pj.length < pi.length := by omega
    obtain ⟨z, hz, e⟩ := later_larger hes hl hsm hstj hsti (hpj.symm.trans hpi) hlt
    rw [← hxi, ← hxj, app_union] at e
    exact no_absorb (ugood (by rw [hxj]; exact srv_tc hstj)) (ugood hz) e

theorem Login_invalidates_smaller_counters_proof : Login_invalidates_smaller_counters := by
  rintro tr h hlin ⟨hsm, -, -⟩ pid otc1 tc1 hn1 otc2 tc2 t1 t2 z hz ⟨⟨h1, h2⟩, e⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨p1, σ1, hs1, hst1, rfl, hp1, ht1⟩ := login_steps hes h1
  obtain ⟨p2, σ2, hs2, hst2, rfl, hp2, ht2⟩ := login_steps hes h2
  replace e := e.symm
  rcases Nat.lt_trichotomy p1.length p2.length with h12 | heq | h21
  · exact h12
  · exfalso
    have h2' : ActionAt (build es) (p1.length + Server_ReceiveOTP_NewSession.nFresh)
        (LAction.user (Action.LoginCounter pid otc2 tc2)) := by
      rw [show p1.length + Server_ReceiveOTP_NewSession.nFresh = p2.length by
        simp [Server_ReceiveOTP_NewSession, heq]]
      exact h2
    have hm := act_in_inst hst1 h2'
    simp only [Server_ReceiveOTP_NewSession, List.mem_cons, List.not_mem_nil, or_false,
      Action.LoginCounter.injEq, reduceCtorEq, false_or] at hm
    rw [hm.2.2, ← ht1, app_union] at e
    exact no_absorb (ugood hn1) (ugood hz) e
  · exfalso
    obtain ⟨w, hw, e'⟩ := later_larger hes hl hsm hst2 hst1 (hp2.symm.trans hp1) h21
    rw [← ht1, ← ht2, ← e] at e'
    simp only [app_union] at e'
    rw [assoc (ugood hn1) (ugood hz) (ugood hw)] at e'
    have hzw := union_normal hz hw
    rw [app_union] at hzw
    exact no_absorb (ugood hn1) (ugood hzw) e'

end Yubikey_and_YubiHSM_multiset
