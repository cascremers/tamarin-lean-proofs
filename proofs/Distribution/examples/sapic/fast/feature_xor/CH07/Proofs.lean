/-
  Design document §14 item 31 (D99): `recentalive_reader`, `noninjectiveagreement_tag` and
  `noninjectiveagreement_reader` of `examples/sapic/fast/feature-xor/CH07.spthy`, on Tamarin's
  translation of the process `!(new ~k; new ~id; !(Reader || Tag))` (an RFID protocol whose tag sends
  `lh(h(c) ⊕ rot(id, h(c)))` for `c = k ⊕ r2 ⊕ r1`, and whose reader answers `rh(h(c) ⊕ rot(id, h(c)))`
  after its check), with Bob DyLean's methodology; built separately, as its theory is also named
  `CH07` (as `examples/features/xor/CH07.spthy`, whose proof `XorCH07Proofs` this one follows).

  `lh` and `rh` are one-way functions (the role `hash`, D86), whose predicate sees the symbol: `lh(z)`
  is a tag's, `rh(z)` a reader's, named by their stored states before the output (the tag's after
  `Challenge(r2, 'Tag')` and `Running(<'R','T', c>)`; the reader's after its check, `Response(k,
  'Reader')` and `Running(<'T','R', c>)`), whose invariants carry the labels and the events. The key
  `k` and the identity `id` are secret; `id`'s usage names its key. The attacker cannot build
  `h(c) ⊕ rot(id, h(c))` (`rot(id, h(c))` occurs in it once), and such a sum determines `id` and `c`
  (`xor2_eq_xor2_x`). The reader's check `if x = lh(…)` is the restriction `predicate_eq` on its
  `Pred_Eq`, whose state records the logged check and, if it holds, the tag's challenge and running
  event; the actions `Alive` and `Commit` record a logged check whose truth gives the lemma.
-/
import Distribution.examples.sapic.fast.feature_xor.CH07.Theory
import Distribution.Shared.SAPIC.FeatureTests
import TamarinDyLean.ProtocolProofs.XorNormal

open DY Tamarin Tamarin.SapicF
open Tamarin.Notation

namespace CH07

-- `lh` and `rh` are one-way functions (design document §16, D86)
#tamarin_proof_traces roles [("lh", .hash), ("rh", .hash)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-- The sum that `lh` and `rh` hide: `h(c) ⊕ rot(id, h(c))`. -/
def zOf (id c : Bytes) : Bytes := xor(h(c), rot(id, h(c)))

/-- `z` is a tag's: a stored tag state after its running event. -/
def tagged (z : Bytes) (tr : ExecTrace) : Prop :=
  ∃ id k r2 r1, z = zOf id (xor(xor(k, r2), r1)) ∧ Stored tr (Fact.State_11112111111 id k r2 r1)

/-- `z` is a reader's: a stored reader state after its commit event. -/
def readered (z : Bytes) (tr : ExecTrace) : Prop :=
  ∃ id k r1 r2 x, z = zOf id (xor(xor(k, r1), r2)) ∧ Stored tr (Fact.State_111111111111111 id k r1 r2 x)

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := True
  hashPred _ _ := True
  uhashPred f z tr := (f = "lh" → tagged z tr.erase) ∧ (f = "rh" → readered z tr.erase)

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h
  uhashPred_later := .inr (by
    intro _ _ _ f z tr1 tr2 _ hle h
    have e := Trace.erase.mono tr1 tr2 hle
    refine ⟨fun hf => ?_, fun hf => ?_⟩
    · obtain ⟨id, k, r2, r1, h1, h2⟩ := h.1 hf
      exact ⟨id, k, r2, r1, h1, h2.later e⟩
    · obtain ⟨id, k, r1, r2, x, h1, h2⟩ := h.2 hf
      exact ⟨id, k, r1, r2, x, h1, h2.later e⟩)

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- The usage of an identity: it names its key. -/
def IdU (k : Bytes) : Usage := { type := "SapicCH07Id", tag := "", data := some k }

/-- A secret value. -/
def ltk (k : Bytes) (tr : ProofTrace) : Prop := k.Invariant tr ∧ k.label tr = Label.secret

theorem ltk_later {k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : ltk k tr1) : ltk k tr2 :=
  ⟨Bytes.Invariant.mono_fast k tr1 tr2 hle h.1,
    by rw [← Bytes.label.mono k tr1 tr2 hle (Bytes.wellFormed_of_invariant k tr1 h.1)]; exact h.2⟩

theorem pub_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : x.Publishable tr1) :
    x.Publishable tr2 := Bytes.Publishable.mono_fast x tr1 tr2 hle h

/-- The key and the identity of a session. -/
def keys (id k : Bytes) (tr : ProofTrace) : Prop :=
  ltk k tr ∧ ltk id tr ∧ id.usage tr = IdU k ∧ isFresh id = true ∧ isFresh k = true

theorem keys_later {id k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : keys id k tr1) : keys id k tr2 :=
  ⟨ltk_later hle h.1, ltk_later hle h.2.1,
    by rw [← Bytes.usage.mono id tr1 tr2 hle (Bytes.wellFormed_of_invariant id tr1 h.2.1.1)]; exact h.2.2.1,
    h.2.2.2⟩

/-- `a @ i` for some `i`. -/
def logged (a : Action) (tr : ExecTrace) : Prop := ∃ i, ActionAt tr i (LAction.user a)

theorem logged_later {a : Action} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : logged a tr1) : logged a tr2 :=
  let ⟨i, hi⟩ := h; ⟨i, actionAt_later hle hi⟩

/-- A tag's challenge before `j`. -/
def chalBefore (j : Nat) (tr : ExecTrace) : Prop :=
  ∃ y l, ActionAt tr l (LAction.user (Action.Challenge y (pub "Tag"))) ∧ l < j

theorem chalBefore_later {j : Nat} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : chalBefore j tr1) :
    chalBefore j tr2 :=
  let ⟨y, l, hl, hlj⟩ := h; ⟨y, l, actionAt_later hle hl, hlj⟩

/-- The reader after its check: the check was logged, and if it holds, a tag challenged and ran with
    the reader's sum `c`. -/
def rchk (id k r1 r2 x : Bytes) (tr : ProofTrace) : Prop :=
  keys id k tr ∧ r1.Publishable tr ∧ r2.Publishable tr ∧ XGood (xor(xor(k, r1), r2)) ∧
    logged (Action.Pred_Eq x lh(zOf id (xor(xor(k, r1), r2)))) tr.erase ∧
    (x = lh(zOf id (xor(xor(k, r1), r2))) →
      (∃ y, logged (Action.Challenge y (pub "Tag")) tr.erase) ∧
      logged (Action.Running ⟪pub "R", pub "T", xor(xor(k, r1), r2)⟫) tr.erase)

theorem rchk_later {id k r1 r2 x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : rchk id k r1 r2 x tr1) :
    rchk id k r1 r2 x tr2 := by
  have e := Trace.erase.mono _ _ hle
  obtain ⟨h1, hr1, hr2, h2, h3, h4⟩ := h
  refine ⟨keys_later hle h1, pub_later hle hr1, pub_later hle hr2, h2, logged_later e h3, fun hx => ?_⟩
  obtain ⟨⟨y, hy⟩, hr⟩ := h4 hx
  exact ⟨⟨y, logged_later e hy⟩, logged_later e hr⟩

/-- The reader after its response: also `Response(k, 'Reader')` at `j`, after the tag's challenge if
    the check holds. -/
def rresp (id k r1 r2 x : Bytes) (tr : ProofTrace) : Prop :=
  rchk id k r1 r2 x tr ∧ ∃ j, ActionAt tr.erase j (LAction.user (Action.Response k (pub "Reader"))) ∧
    (x = lh(zOf id (xor(xor(k, r1), r2))) → chalBefore j tr.erase)

theorem rresp_later {id k r1 r2 x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2)
    (h : rresp id k r1 r2 x tr1) : rresp id k r1 r2 x tr2 := by
  have e := Trace.erase.mono _ _ hle
  obtain ⟨h1, j, hj, h2⟩ := h
  exact ⟨rchk_later hle h1, j, actionAt_later e hj, fun hx => chalBefore_later e (h2 hx)⟩

/-- The reader after its running event. -/
def rrun (id k r1 r2 x : Bytes) (tr : ProofTrace) : Prop :=
  rresp id k r1 r2 x tr ∧ logged (Action.Running ⟪pub "T", pub "R", xor(xor(k, r1), r2)⟫) tr.erase

theorem rrun_later {id k r1 r2 x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : rrun id k r1 r2 x tr1) :
    rrun id k r1 r2 x tr2 := ⟨rresp_later hle h.1, logged_later (Trace.erase.mono _ _ hle) h.2⟩

/-- The tag after its running event. -/
def trun (id k r2 r1 : Bytes) (tr : ProofTrace) : Prop :=
  keys id k tr ∧ r1.Publishable tr ∧ r2.Publishable tr ∧ XGood (xor(xor(k, r2), r1)) ∧
    logged (Action.Challenge r2 (pub "Tag")) tr.erase ∧
    logged (Action.Running ⟪pub "R", pub "T", xor(xor(k, r2), r1)⟫) tr.erase

theorem trun_later {id k r2 r1 : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : trun id k r2 r1 tr1) :
    trun id k r2 r1 tr2 := by
  have e := Trace.erase.mono _ _ hle
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨keys_later hle h1, pub_later hle h2, pub_later hle h3, h4, logged_later e h5, logged_later e h6⟩

/-- What `Alive(k, 'Reader')` needs: a reader's response with `k`, after a tag's challenge if its
    logged check holds. -/
def aliveR (k : Bytes) (tr : ExecTrace) : Prop :=
  ∃ j a b, ActionAt tr j (LAction.user (Action.Response k (pub "Reader"))) ∧
    logged (Action.Pred_Eq a b) tr ∧ (a = b → chalBefore j tr)

theorem aliveR_later {k : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : aliveR k tr1) : aliveR k tr2 :=
  let ⟨j, a, b, hj, hq, hc⟩ := h
  ⟨j, a, b, actionAt_later hle hj, logged_later hle hq, fun e => chalBefore_later hle (hc e)⟩

/-- The tag after it received the reader's answer. -/
def talive (id k r2 r1 : Bytes) (tr : ProofTrace) : Prop :=
  keys id k tr ∧ aliveR k tr.erase ∧ logged (Action.Running ⟪pub "T", pub "R", xor(xor(k, r2), r1)⟫) tr.erase

theorem talive_later {id k r2 r1 : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : talive id k r2 r1 tr1) :
    talive id k r2 r1 tr2 :=
  have e := Trace.erase.mono _ _ hle
  ⟨keys_later hle h.1, aliveR_later e h.2.1, logged_later e h.2.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .State_11 k => ltk k tr
    | .State_111 id k | .Semistate_1111 id k | .State_1111 id k | .State_11111 id k | .State_11112 id k
    | .State_111111 id k | .State_111121 id k => keys id k tr
    | .State_1111111 id k r1 | .State_11111111 id k r1 | .State_111111111 id k r1 |
      .State_1111211 id k r1 => keys id k tr ∧ r1.Publishable tr
    | .State_1111111111 id k r1 r2 x => keys id k tr ∧ r1.Publishable tr ∧ r2.Publishable tr ∧ x.Publishable tr
    | .State_11111111111 id k r1 r2 x | .State_111111111111 id k r1 r2 x => rchk id k r1 r2 x tr
    | .State_1111111111111 id k r1 r2 x => rresp id k r1 r2 x tr
    | .State_11111111111111 id k r1 r2 x | .State_111111111111111 id k r1 r2 x => rrun id k r1 r2 x tr
    | .State_11112111 id k r2 r1 | .State_111121111 id k r2 r1 =>
        keys id k tr ∧ r1.Publishable tr ∧ r2.Publishable tr
    | .State_1111211111 id k r2 r1 => keys id k tr ∧ r1.Publishable tr ∧ r2.Publishable tr ∧
        logged (Action.Challenge r2 (pub "Tag")) tr.erase
    | .State_11112111111 id k r2 r1 | .State_111121111111 id k r2 r1 => trun id k r2 r1 tr
    | .State_1111211111111 id k r2 r1 | .State_11112111111111 id k r2 r1 => talive id k r2 r1 tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    have e := Trace.erase.mono _ _ hle
    cases f with
    | State_11 => exact ltk_later hle h
    | State_111 | Semistate_1111 | State_1111 | State_11111 | State_11112 | State_111111 | State_111121 =>
      exact keys_later hle h
    | State_1111111 | State_11111111 | State_111111111 | State_1111211 => exact ⟨keys_later hle h.1, pub_later hle h.2⟩
    | State_1111111111 =>
      exact ⟨keys_later hle h.1, pub_later hle h.2.1, pub_later hle h.2.2.1, pub_later hle h.2.2.2⟩
    | State_11111111111 | State_111111111111 => exact rchk_later hle h
    | State_1111111111111 => exact rresp_later hle h
    | State_11111111111111 | State_111111111111111 => exact rrun_later hle h
    | State_11112111 | State_111121111 => exact ⟨keys_later hle h.1, pub_later hle h.2.1, pub_later hle h.2.2⟩
    | State_1111211111 =>
      exact ⟨keys_later hle h.1, pub_later hle h.2.1, pub_later hle h.2.2.1, logged_later e h.2.2.2⟩
    | State_11112111111 | State_111121111111 => exact trun_later hle h
    | State_1111211111111 | State_11112111111111 => exact talive_later hle h
    | _ => trivial

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Alive k t => t = pub "Reader" → aliveR k tr.erase
    | .Commit t => logged (Action.Running t) tr.erase ∨
        ∃ a b, logged (Action.Pred_Eq a b) tr.erase ∧ (a = b → logged (Action.Running t) tr.erase)
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

theorem hh (x : Bytes) : h(x) = node "h" [x] := app_free sig_known rfl (by decide)
theorem hrot (a b : Bytes) : rot(a, b) = node "rot" [a, b] := app_free sig_known rfl (by decide)
theorem hlh (x : Bytes) : lh(x) = node "lh" [x] := app_free sig_known rfl (by decide)
theorem hrh (x : Bytes) : rh(x) = node "rh" [x] := app_free sig_known rfl (by decide)
theorem xor2 (a b : Bytes) : xor(a, b) = mkXor [a, b] := app_xor sig_xor [a, b]

theorem role_lh : AppRoles.role "lh" = some .hash := rfl
theorem role_rh : AppRoles.role "rh" = some .hash := rfl
theorem shape_rot (a b : Bytes) : shape "rot" [a, b] = .other := rfl

/-- A value with the label `pub` is publishable. -/
theorem pub_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun _ _ c => c⟩

/-- A secret value is not publishable. -/
theorem ltk_not_pub {k : Bytes} {tr : ProofTrace} (hk : ltk k tr) (hp : k.Publishable tr) : False := by
  have hc := corrupt_of_canFlow hp.2
  rw [hk.2] at hc
  exact Label.not_isCorrupt_secret _ hc

/-- A secret value has exactly its usage. -/
theorem usage_of {k : Bytes} {u : Usage} {tr : ProofTrace} (hk : ltk k tr) (h : k.HasUsage u tr) :
    k.usage tr = u := by
  rcases h with hu | hu
  · exact hu
  · exact (secret_not_pub (by rw [← hk.2]; exact hu)).elim

/-- An action logged on the trace is logged before its length. -/
theorem actionAt_lt {tr : ProofTrace} {j : Nat} {a : LAction Action} (h : ActionAt tr.erase j a) :
    j < tr.length := by
  obtain ⟨ri, hri, -⟩ := h
  have := Trace.lt_length_of_eventLoggedAt _ _ _ hri
  rw [Trace.length_erase] at this; omega

/-! ## Sums `h(c) ⊕ rot(id, h(c))` -/

theorem hZ : ∀ n, sig.hasSym "zero" n = true → n = 0 := by
  intro n h
  have hall : (sig.funs.all fun s => s.name != "zero" || s.arity == 0) = true := by decide
  obtain ⟨s, hs, hsn⟩ := List.any_eq_true.1 h
  have := List.all_eq_true.1 hall s hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hsn
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  rcases this with h1 | h1
  · exact absurd hsn.1 h1
  · omega

theorem good (hd : BytesDisjoint) {b : Bytes} (h : IsNormal sig b) : XGood b :=
  isNormal_xgood hd sig_multiset sig_dh sig_xor hZ (by decide) h

theorem good_fresh (hd : BytesDisjoint) {b : Bytes} (h : isFresh b = true) : XGood b :=
  .atom b (view_none_of_fresh hd h)

theorem good_xor {a b : Bytes} (ga : XGood a) (gb : XGood b) : XGood (xor(a, b)) := by
  rw [xor2]
  exact mkXor_good (by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h
    · rw [h]; exact ga
    · rw [h]; exact gb)

theorem good_h {c : Bytes} (gc : XGood c) : XGood (h(c)) := by
  rw [hh]
  exact .app "h" [c] (by decide) (by decide) (by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rw [hy]; exact gc)

theorem good_rot {a b : Bytes} (ga : XGood a) (gb : XGood b) : XGood (rot(a, b)) := by
  rw [hrot]
  exact .app "rot" [a, b] (by decide) (by decide) (by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h
    · rw [h]; exact ga
    · rw [h]; exact gb)

theorem xa_h (c : Bytes) : XAtom (h(c)) := by rw [hh]; exact xorArgs_node (by decide) (by decide)
theorem xa_rot (a b : Bytes) : XAtom (rot(a, b)) := by rw [hrot]; exact xorArgs_node (by decide) (by decide)

theorem rot_ne_h (a b c : Bytes) : rot(a, b) ≠ h(c) := by
  rw [hrot, hh]; intro he; exact absurd (node_inj he).1 (by decide)

/-- **A sum `h(c) ⊕ rot(id, h(c))` determines `id` and `c`.** -/
theorem rot_sum_inj {id id' c c' : Bytes} (gid : XGood id) (gid' : XGood id') (gc : XGood c) (gc' : XGood c')
    (he : zOf id c = zOf id' c') : id = id' ∧ c = c' := by
  unfold zOf at he
  rw [xor2, xor2] at he
  rcases xor2_eq_xor2_x (good_h gc) (good_rot gid (good_h gc)) (good_h gc') (good_rot gid' (good_h gc'))
      (xa_h _) (xa_rot _ _) (xa_h _) (xa_rot _ _) (fun e => rot_ne_h _ _ _ e.symm) he with ⟨e1, e2⟩ | ⟨e1, -⟩
  · rw [hh, hh] at e1
    have hc := (node_inj e1).2
    simp only [List.cons.injEq, and_true] at hc
    rw [hrot, hrot] at e2
    obtain ⟨-, e⟩ := node_inj e2
    simp only [List.cons.injEq, and_true] at e
    exact ⟨e.1, hc⟩
  · exact absurd e1.symm (rot_ne_h _ _ _)

/-- The attacker cannot build `h(c) ⊕ rot(id, h(c))` for a secret `id`: it holds `rot(id, h(c))` once. -/
theorem rot_sum_not_pub {tr : ProofTrace} {id c : Bytes} (hid : ltk id tr) (gid : XGood id) (gc : XGood c)
    (hz : (zOf id c).Publishable tr) : False := by
  unfold zOf at hz
  rw [xor2] at hz
  have hcnt : (xorArgs (mkXor [h(c), rot(id, h(c))])).count (rot(id, h(c))) % 2 = 1 := by
    rw [count_xor2_x (good_h gc) (good_rot gid (good_h gc)) (xa_h _) (xa_rot _ _)]
    have hne : h(c) ≠ rot(id, h(c)) := fun e => rot_ne_h _ _ _ e.symm
    simp [hne]
  have hr := pub_of_count hz hcnt
  rw [hrot] at hr
  exact ltk_not_pub hid (node_args_publishable (by decide) (shape_rot _ _) (by decide) hr id (by simp))

theorem xor_Invariant {tr : ProofTrace} {a b : Bytes} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (xor(a, b)).Invariant tr := by
  rw [xor2]
  exact mkXor_Invariant (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)

theorem zOf_Invariant {tr : ProofTrace} {id c : Bytes} (hid : id.Invariant tr) (hc : c.Invariant tr) :
    (zOf id c).Invariant tr := by
  have hH : (h(c)).Invariant tr := by
    rw [hh]; exact (hash_publishable hc trivial trivial).1
  refine xor_Invariant hH ?_
  rw [hrot]
  refine node_Invariant_other (shape_rot _ _) ?_
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact hid
  · exact hH

/-- **A received `lh(z)` is a tag's**, for the reader's secret `id`. -/
theorem lh_core {tr : ProofTrace} {id c : Bytes} (hid : ltk id tr) (gid : XGood id) (gc : XGood c)
    (hm : (lh(zOf id c)).Publishable tr) : tagged (zOf id c) tr.erase := by
  rw [hlh] at hm
  rcases uhash_inv role_lh (by decide) hm trivial with hz | hp
  · exact (rot_sum_not_pub hid gid gc hz).elim
  · exact hp.1 rfl

/-- **A received `rh(z)` is a reader's**, for the tag's secret `id`. -/
theorem rh_core {tr : ProofTrace} {id c : Bytes} (hid : ltk id tr) (gid : XGood id) (gc : XGood c)
    (hm : (rh(zOf id c)).Publishable tr) : readered (zOf id c) tr.erase := by
  rw [hrh] at hm
  rcases uhash_inv role_rh (by decide) hm trivial with hz | hp
  · exact (rot_sum_not_pub hid gid gc hz).elim
  · exact hp.2 rfl

/-! ## The rules keep the invariant -/

/-- A rule without outputs whose actions have trivial invariants, and whose conclusions' invariants
    follow from its premises'. -/
theorem pass_ok (r : Rule Fact Action) (hout : ∀ σ fr, r.outs σ fr = [])
    (hact : ∀ σ fr, ∀ a ∈ r.actions σ fr, ∀ as tr, ActInv.inv a as tr)
    (hconc : ∀ σ fr (tr tr' : ProofTrace), tr ≤ tr' →
      (∀ p ∈ r.prems σ fr, PersistentGlobalState.GlobalStateInv.Invariant p.fact tr) →
      ∀ c ∈ r.concs σ fr, FactInv.inv c tr') :
    RuleInv r (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨?_, fun tr' hle _ _ => ⟨hconc σ fr tr tr' hle hprems, by simp [hout]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  exact hact σ fr a ha _ _⟩

set_option hygiene false in
/-- A rule whose conclusions have the invariant of its first premise (or a trivial one). -/
macro "pass " R:ident : tactic => `(tactic| (
  refine pass_ok _ (fun _ _ => rfl) (by simp [ActInv.inv, $R:ident]) ?_
  intro σ fr tr tr' hle hp c hc
  simp only [$R:ident, List.mem_cons, List.not_mem_nil, or_false] at hc
  all_goals first
    | (have h0 := prem_k hp 0 rfl
       simp only [Prem.fact, stateInv_user] at h0
       repeat' (first | (rcases hc with rfl | hc) | subst hc)
       all_goals first | trivial | exact FactInv.inv_later _ tr tr' hle h0)
    | (repeat' (first | (rcases hc with rfl | hc) | subst hc)
       all_goals trivial)))

theorem newk_ok : RuleInv newk_0_1 (fun _ _ => (fun _ => Label.secret, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, newk_0_1, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newk_0_1]⟩⟩
  intro c hc
  simp only [newk_0_1, List.mem_singleton] at hc
  subst hc
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  exact ⟨hi, hl⟩⟩

theorem newid_ok : RuleInvF newid_0_11 (fun σ _ => (fun _ => Label.secret, IdU σ.«k.1»)) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, newid_0_11, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newid_0_11]⟩⟩
  intro c hc
  simp only [newid_0_11, List.mem_singleton] at hc
  subst hc
  obtain ⟨hi, hl, hu⟩ := lift3 hle (hfr 0 (by decide))
  exact ⟨ltk_later hle h, ⟨hi, hl⟩, usage_of ⟨hi, hl⟩ hu, (hpos 0 (by decide)).1, hwf⟩⟩

theorem newr1_ok : RuleInv newr_0_111111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, newr_0_111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newr_0_111111]⟩⟩
  intro c hc
  simp only [newr_0_111111, List.mem_singleton] at hc
  subst hc
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  exact ⟨keys_later hle h, pub_label hi hl⟩⟩

theorem outr_ok : RuleInv outr_0_11111111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, outr_0_11111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [outr_0_11111111, List.mem_singleton] at hc
    subst hc
    exact ⟨keys_later hle h.1, pub_later hle h.2⟩
  · intro m hm
    simp only [outr_0_11111111, List.mem_singleton] at hm
    subst hm
    exact pub_later hle h.2⟩

theorem inrx_ok : RuleInv inrx_0_111111111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  have h3 := prem_k hprems 1 rfl
  simp only [Prem.fact, stateInv_user, stateInv_In] at h h3
  have hr2 := tuple_args_publishable sig_known rfl h3 (by simp) σ.«r2.1» (by simp)
  have hx := tuple_args_publishable sig_known rfl h3 (by simp) σ.«x.1» (by simp)
  refine ⟨by simp [eventInv_mkInstance, inrx_0_111111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [inrx_0_111111111]⟩⟩
  intro c hc
  simp only [inrx_0_111111111, List.mem_singleton] at hc
  subst hc
  exact ⟨keys_later hle h.1, pub_later hle h.2, pub_later hle hr2, pub_later hle hx⟩⟩

/-- **The reader's check**: logged, and if it holds, the received `lh(z)` was a tag's, which challenged
    and ran with the reader's sum. -/
theorem check_ok : RuleInv ifxlhhkrrrotidhkrr_0_1111111111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf htr _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨hk, hr1, hr2, hx⟩ := h
  have hd := bytes_disjoint
  have gid := good_fresh hd hwf.1
  have gc : XGood (xor(xor(σ.«k.1», σ.«r1.1»), σ.«r2.1»)) :=
    good_xor (good_xor (good_fresh hd hwf.2.1) (good_fresh hd hwf.2.2.1)) (good hd hwf.2.2.2.1)
  refine ⟨by simp [eventInv_mkInstance, ifxlhhkrrrotidhkrr_0_1111111111, ActInv.inv],
    fun tr' hle _ hlog => ⟨?_, by simp [ifxlhhkrrrotidhkrr_0_1111111111]⟩⟩
  intro c hc
  simp only [ifxlhhkrrrotidhkrr_0_1111111111, List.mem_singleton] at hc
  subst hc
  have e := Trace.erase.mono _ _ hle
  refine ⟨keys_later hle hk, pub_later hle hr1, pub_later hle hr2, gc,
    actionAt_of_logged hlog (List.mem_singleton.2 rfl), fun he => ?_⟩
  rw [he] at hx
  obtain ⟨id', k', r2', r1', hz, u, hu⟩ := lh_core hk.2.1 gid gc hx
  have hst := stored_inv htr (f := LFact.user (Fact.State_11112111111 id' k' r2' r1')) hu
  obtain ⟨hk', -, -, gc', ⟨l, hl⟩, ⟨j, hj⟩⟩ := hst
  obtain ⟨-, hcc⟩ := rot_sum_inj gid (good_fresh hd hk'.2.2.2.1) gc gc' hz
  have e' := Trace.le_trans _ _ _ (prefix_erase_le tr u) e
  refine ⟨⟨r2', l, actionAt_later e' hl⟩, j, ?_⟩
  rw [hcc]
  exact actionAt_later e' hj⟩

theorem aliveT_ok : RuleInv eventAlivekTag_0_11111111111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [eventAlivekTag_0_11111111111]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [eventAlivekTag_0_11111111111, List.mem_singleton] at ha
    subst ha
    exact fun ht => absurd ht (pub_ne (by decide))
  · intro c hc
    simp only [eventAlivekTag_0_11111111111, List.mem_singleton] at hc
    subst hc
    exact rchk_later hle h⟩

/-- **The reader's response**, logged at the length of the trace before it: after the tag's challenge,
    if the check holds. -/
theorem respR_ok : RuleInvF eventResponsekReader_0_111111111111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, eventResponsekReader_0_111111111111, ActInv.inv],
    fun tr' hle _ hlog => ⟨?_, by simp [eventResponsekReader_0_111111111111]⟩⟩
  intro c hc
  simp only [eventResponsekReader_0_111111111111, List.mem_singleton] at hc
  subst hc
  have e := Trace.erase.mono _ _ hle
  refine ⟨rchk_later hle h, tr.length, actionAt_of_loggedAt hlog (List.mem_singleton.2 rfl), fun he => ?_⟩
  obtain ⟨⟨y, l, hl⟩, -⟩ := h.2.2.2.2.2 he
  exact ⟨y, l, actionAt_later e hl, actionAt_lt hl⟩⟩

theorem runR_ok : RuleInv eventRunningTRkrr_0_1111111111111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, eventRunningTRkrr_0_1111111111111, ActInv.inv],
    fun tr' hle _ hlog => ⟨?_, by simp [eventRunningTRkrr_0_1111111111111]⟩⟩
  intro c hc
  simp only [eventRunningTRkrr_0_1111111111111, List.mem_singleton] at hc
  subst hc
  exact ⟨rresp_later hle h, actionAt_of_logged hlog (List.mem_singleton.2 rfl)⟩⟩

theorem commitR_ok : RuleInv eventCommitRTkrr_0_11111111111111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [eventCommitRTkrr_0_11111111111111]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [eventCommitRTkrr_0_11111111111111, List.mem_singleton] at ha
    subst ha
    obtain ⟨⟨⟨-, -, -, -, hq, hc⟩, -⟩, -⟩ := h
    exact .inr ⟨_, _, hq, fun he => (hc he).2⟩
  · intro c hc
    simp only [eventCommitRTkrr_0_11111111111111, List.mem_singleton] at hc
    subst hc
    exact rrun_later hle h⟩

/-- **The reader's answer `rh(z)`**: the predicate of `rh` holds, as its state is stored. -/
theorem outR_ok : RuleInvP outrhhkrrrotidhkrr_0_111111111111111 (fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hlen hprems hst
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  have hl1 : hs.length = 1 := by rw [hlen]; simp [outrhhkrrrotidhkrr_0_111111111111111]
  match hs, hl1 with
  | [u], _ =>
  have hu := prem_k hst 0 rfl
  simp only [Prem.fact] at hu
  refine ⟨by simp [eventInv_mkInstance, outrhhkrrrotidhkrr_0_111111111111111, ActInv.inv],
    fun tr' hle _ _ => ⟨by simp [outrhhkrrrotidhkrr_0_111111111111111, FactInv.inv], ?_⟩⟩
  intro o ho
  simp only [outrhhkrrrotidhkrr_0_111111111111111, List.mem_singleton] at ho
  subst ho
  obtain ⟨⟨⟨hk, hr1, hr2, -⟩, -⟩, -⟩ := h
  have hk' := keys_later hle hk
  have hx : (zOf σ.«id.1» (xor(xor(σ.«k.1», σ.«r1.1»), σ.«r2.1»))).Invariant tr' :=
    zOf_Invariant hk'.2.1.1 (xor_Invariant (xor_Invariant hk'.1.1 (pub_later hle hr1).1) (pub_later hle hr2).1)
  rw [hrh]
  refine uhash_publishable role_rh (by decide) hx trivial ⟨fun hf => absurd hf (by decide), fun _ => ?_⟩
  exact ⟨σ.«id.1», σ.«k.1», σ.«r1.1», σ.«r2.1», σ.«x.1», rfl, Stored.later (Trace.erase.mono _ _ hle) ⟨u, hu⟩⟩⟩

theorem inr_ok : RuleInv inr_0_111121 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  have h2 := prem_k hprems 1 rfl
  simp only [Prem.fact, stateInv_user, stateInv_In] at h h2
  refine ⟨by simp [eventInv_mkInstance, inr_0_111121, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [inr_0_111121]⟩⟩
  intro c hc
  simp only [inr_0_111121, List.mem_singleton] at hc
  subst hc
  exact ⟨keys_later hle h, pub_later hle h2⟩⟩

theorem newr2_ok : RuleInv newr_0_1111211 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, newr_0_1111211, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newr_0_1111211]⟩⟩
  intro c hc
  simp only [newr_0_1111211, List.mem_singleton] at hc
  subst hc
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  exact ⟨keys_later hle h.1, pub_later hle h.2, pub_label hi hl⟩⟩

theorem chalT_ok : RuleInv eventChallengerTag_0_111121111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, eventChallengerTag_0_111121111, ActInv.inv],
    fun tr' hle _ hlog => ⟨?_, by simp [eventChallengerTag_0_111121111]⟩⟩
  intro c hc
  simp only [eventChallengerTag_0_111121111, List.mem_singleton] at hc
  subst hc
  exact ⟨keys_later hle h.1, pub_later hle h.2.1, pub_later hle h.2.2, actionAt_of_logged hlog (List.mem_singleton.2 rfl)⟩⟩

theorem runT_ok : RuleInv eventRunningRTkrr_0_1111211111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  have hd := bytes_disjoint
  refine ⟨by simp [eventInv_mkInstance, eventRunningRTkrr_0_1111211111, ActInv.inv],
    fun tr' hle _ hlog => ⟨?_, by simp [eventRunningRTkrr_0_1111211111]⟩⟩
  intro c hc
  simp only [eventRunningRTkrr_0_1111211111, List.mem_singleton] at hc
  subst hc
  exact ⟨keys_later hle h.1, pub_later hle h.2.1, pub_later hle h.2.2.1,
    good_xor (good_xor (good_fresh hd hwf.2.1) (good_fresh hd hwf.2.2.1)) (good hd hwf.2.2.2),
    logged_later (Trace.erase.mono _ _ hle) h.2.2.2, actionAt_of_logged hlog (List.mem_singleton.2 rfl)⟩⟩

/-- **The tag's message `<r2, lh(z)>`**: the predicate of `lh` holds, as its state is stored. -/
theorem outT_ok : RuleInvP outrlhhkrrrotidhkrr_0_11112111111 (fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hlen hprems hst
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  have hl1 : hs.length = 1 := by rw [hlen]; simp [outrlhhkrrrotidhkrr_0_11112111111]
  match hs, hl1 with
  | [u], _ =>
  have hu := prem_k hst 0 rfl
  simp only [Prem.fact] at hu
  refine ⟨by simp [eventInv_mkInstance, outrlhhkrrrotidhkrr_0_11112111111, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [outrlhhkrrrotidhkrr_0_11112111111, List.mem_singleton] at hc
    subst hc
    exact trun_later hle h
  · intro o ho
    simp only [outrlhhkrrrotidhkrr_0_11112111111, List.mem_singleton] at ho
    subst ho
    obtain ⟨hk, hr1, hr2, -⟩ := trun_later hle h
    have hx : (zOf σ.«id.1» (xor(xor(σ.«k.1», σ.«r2.2»), σ.«r1.2»))).Invariant tr' :=
      zOf_Invariant hk.2.1.1 (xor_Invariant (xor_Invariant hk.1.1 hr2.1) hr1.1)
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hr2, ?_⟩
    rw [hlh]
    refine uhash_publishable role_lh (by decide) hx trivial ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
    exact ⟨σ.«id.1», σ.«k.1», σ.«r2.2», σ.«r1.2», rfl, Stored.later (Trace.erase.mono _ _ hle) ⟨u, hu⟩⟩⟩

/-- **The tag accepts `rh(z)`**: a reader's, with the tag's identity, key and sum, whose response
    came after a tag's challenge if its logged check holds, and which ran with the tag's sum. -/
theorem inT_ok : RuleInv inrhhkrrrotidhkrr_0_111121111111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ htr _ _ hprems
  have h := prem_k hprems 0 rfl
  have h2 := prem_k hprems 1 rfl
  simp only [Prem.fact, stateInv_user, stateInv_In] at h h2
  obtain ⟨hk, -, -, gc, -, -⟩ := h
  have hd := bytes_disjoint
  have gid := good_fresh hd hk.2.2.2.1
  obtain ⟨id', k', r1', r2', x', hz, u, hu⟩ := rh_core hk.2.1 gid gc h2
  have hst := stored_inv htr (f := LFact.user (Fact.State_111111111111111 id' k' r1' r2' x')) hu
  obtain ⟨⟨⟨hk', -, -, gc', hq, -⟩, j, hj, hcj⟩, hrun⟩ := hst
  obtain ⟨rfl, hcc⟩ := rot_sum_inj gid (good_fresh hd hk'.2.2.2.1) gc gc' hz
  -- the key: the identity's usage names it
  have hkk : k' = σ.«k.1» := by
    have e1 := hk.2.2.1
    have e2 := hk'.2.2.1
    rw [Bytes.usage.mono _ _ _ (Trace.prefix_le tr u) (Bytes.wellFormed_of_invariant _ _ hk'.2.1.1)] at e2
    have := e2.symm.trans e1
    simp only [IdU, Usage.mk.injEq, Option.some.injEq, true_and] at this
    exact this
  subst hkk
  have e := prefix_erase_le tr u
  refine ⟨by simp [eventInv_mkInstance, inrhhkrrrotidhkrr_0_111121111111, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [inrhhkrrrotidhkrr_0_111121111111]⟩⟩
  intro c hc
  simp only [inrhhkrrrotidhkrr_0_111121111111, List.mem_singleton] at hc
  subst hc
  have e' := Trace.le_trans _ _ _ e (Trace.erase.mono _ _ hle)
  refine ⟨keys_later hle hk, ⟨j, _, _, actionAt_later e' hj, logged_later e' hq,
    fun hx => chalBefore_later e' (hcj hx)⟩, ?_⟩
  rw [hcc]
  exact logged_later e' hrun⟩

theorem aliveR_ok : RuleInv eventAlivekReader_0_1111211111111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨?_, fun tr' hle _ _ => ⟨?_, by simp [eventAlivekReader_0_1111211111111]⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [eventAlivekReader_0_1111211111111, List.mem_singleton] at ha
    subst ha
    exact fun _ => h.2.1
  · intro c hc
    simp only [eventAlivekReader_0_1111211111111, List.mem_singleton] at hc
    subst hc
    exact talive_later hle h⟩

theorem commitT_ok : RuleInv eventCommitTRkrr_0_11112111111111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨?_, fun tr' hle _ _ => ⟨by simp [eventCommitTRkrr_0_11112111111111, FactInv.inv],
    by simp [eventCommitTRkrr_0_11112111111111]⟩⟩
  rw [eventInv_mkInstance]
  intro a ha
  simp only [eventCommitTRkrr_0_11112111111111, List.mem_singleton] at ha
  subst ha
  exact .inl h.2.2⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvP r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, RuleInv.toP (by pass Init)⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_)⟩
  · exact ⟨_, RuleInv.toP (by pass p_1_)⟩
  · exact ⟨_, newk_ok.toP⟩
  · exact ⟨_, newid_ok.toP⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_111)⟩
  · exact ⟨_, RuleInv.toP (by pass p_1_111)⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_1111)⟩
  · exact ⟨_, RuleInv.toP (by pass Reader_0_11111)⟩
  · exact ⟨_, newr1_ok.toP⟩
  · exact ⟨_, RuleInv.toP (by pass eventChallengerReader_0_1111111)⟩
  · exact ⟨_, outr_ok.toP⟩
  · exact ⟨_, inrx_ok.toP⟩
  · exact ⟨_, check_ok.toP⟩
  · exact ⟨_, RuleInv.toP (by pass ifxlhhkrrrotidhkrr_1_1111111111)⟩
  · exact ⟨_, aliveT_ok.toP⟩
  · exact ⟨_, respR_ok.toP⟩
  · exact ⟨_, runR_ok.toP⟩
  · exact ⟨_, commitR_ok.toP⟩
  · exact ⟨_, outR_ok⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_1111111111111111)⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_11111111112)⟩
  · exact ⟨_, RuleInv.toP (by pass Tag_0_11112)⟩
  · exact ⟨_, inr_ok.toP⟩
  · exact ⟨_, newr2_ok.toP⟩
  · exact ⟨_, RuleInv.toP (by pass eventResponsekTag_0_11112111)⟩
  · exact ⟨_, chalT_ok.toP⟩
  · exact ⟨_, runT_ok.toP⟩
  · exact ⟨_, outT_ok⟩
  · exact ⟨_, inT_ok.toP⟩
  · exact ⟨_, aliveR_ok.toP⟩
  · exact ⟨_, commitT_ok.toP⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_111121111111111)⟩

/-! ## The lemmas -/

/-- **`recentalive_reader`**: `Alive(k, 'Reader')` records a reader's response with `k` and its
    logged check, which holds (restriction `predicate_eq`), so a tag's challenge came before the
    response, which came before `Alive`. -/
theorem recentalive_reader_proof : recentalive_reader := by
  intro tr h _ hres x i hi
  obtain ⟨heq, -⟩ := hres
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  obtain ⟨ri, hri, -, hall⟩ := act_inv hinv hi
  obtain ⟨j, a, b, hj, ⟨q, hq⟩, hc⟩ := hall rfl
  rw [Trace.erase_prefix] at hj hq
  obtain ⟨y, l, hl, hlj⟩ := hc (heq _ _ _ (actionAt_prefix hq).2)
  rw [Trace.erase_prefix] at hl
  exact ⟨y, j, l, ⟨⟨(actionAt_prefix hl).2, (actionAt_prefix hj).2⟩, hlj⟩, (actionAt_prefix hj).1⟩

/-- Both agreement lemmas: `Commit(t)` records `Running(t)`, or a logged check that gives it when it
    holds (restriction `predicate_eq`). -/
theorem running_of_commit {tr : ExecTrace} (h : tr.Reachable transition) (hres : Restrictions tr) {t : Bytes}
    {i : Nat} (hi : ActionAt tr i (LAction.user (Action.Commit t))) :
    ∃ j, ActionAt tr j (LAction.user (Action.Running t)) := by
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  obtain ⟨ri, hri, -, hall⟩ := act_inv hinv hi
  rcases hall with ⟨j, hj⟩ | ⟨a, b, ⟨q, hq⟩, himp⟩
  · rw [Trace.erase_prefix] at hj
    exact ⟨j, (actionAt_prefix hj).2⟩
  · rw [Trace.erase_prefix] at hq
    obtain ⟨j, hj⟩ := himp (hres.1 _ _ _ (actionAt_prefix hq).2)
    rw [Trace.erase_prefix] at hj
    exact ⟨j, (actionAt_prefix hj).2⟩

theorem noninjectiveagreement_tag_proof : noninjectiveagreement_tag :=
  fun _ h _ hres _ _ hi => running_of_commit h hres hi

theorem noninjectiveagreement_reader_proof : noninjectiveagreement_reader :=
  fun _ h _ hres _ _ hi => running_of_commit h hres hi

end CH07
