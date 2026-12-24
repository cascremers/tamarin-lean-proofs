/-
  Design document §16: the lemma `recentalive_reader` of `examples/features/xor/obsolete/CHx.spthy`
  (a variant of CH07 whose tag sends `lh(rot(id, H))` and whose reader answers `rh(rot(id, H))`),
  proven with Bob DyLean's methodology, without hypotheses.

  `lh` and `rh` are one-way functions (the role `hash`, D86). The identity `id` is secret, so the
  attacker cannot build `rot(id, H)`: an `lh(rot(id, H))` is a tag's (a step with
  `Challenge(r2, 'Tag')`), an `rh(rot(id, H))` a reader's (a step with `Response(k, 'Reader')` for
  the key `k` of `id`, after a tag's `Challenge`, as the reader received a tag's `lh`).
-/
import Distribution.examples.features.xor.obsolete.CHx.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.XorNormal

open DY Tamarin
open Tamarin.Notation

namespace CHx

-- `lh` and `rh` are one-way functions (design document §16, D86)
#tamarin_proof_traces roles [("lh", .hash), ("rh", .hash)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-- `z = rot(id, hash)` is a tag's: a tag step at `j` logged `Challenge(y, 'Tag')`. -/
def tagged (z : Bytes) (tr : ExecTrace) : Prop :=
  ∃ j y id hash, ActionAt tr j (LAction.user (Action.Challenge y (pub "Tag"))) ∧ z = rot(id, hash)

/-- `k` and `id` come from one step of `Setup`: consecutive fresh values. -/
def pairKey (k id : Bytes) : Prop := ∃ p, k = freshAt p ∧ id = freshAt (p + 1)

/-- `z = rot(id, hash)` is a reader's: a reader step at `j` logged `Response(k, 'Reader')` for the key
    `k` of `id`, after a tag's `Challenge`. -/
def readered (z : Bytes) (tr : ExecTrace) : Prop :=
  ∃ j id k, ActionAt tr j (LAction.user (Action.Response k (pub "Reader"))) ∧ pairKey k id ∧
    (∃ hash, z = rot(id, hash)) ∧ ∃ y l, ActionAt tr l (LAction.user (Action.Challenge y (pub "Tag"))) ∧ l < j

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
    · obtain ⟨j, y, id, hash, h1, h2⟩ := h.1 hf
      exact ⟨j, y, id, hash, actionAt_later e h1, h2⟩
    · obtain ⟨j, id, k, h1, h2, h3, y, l, h4, h5⟩ := h.2 hf
      exact ⟨j, id, k, actionAt_later e h1, h2, h3, y, l, actionAt_later e h4, h5⟩)

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A value of `Setup`: a fresh value with the secret label. -/
def ltk (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage Usage.nothing tr ∧ isFresh k = true

theorem ltk_later {k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : ltk k tr1) : ltk k tr2 :=
  let h3 := lift3 hle ⟨h.1, h.2.1, h.2.2.1⟩
  ⟨h3.1, h3.2.1, h3.2.2, h.2.2.2⟩

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Reader k id => ltk k tr ∧ ltk id tr ∧ pairKey k id
    | .Tag k id => ltk k tr ∧ ltk id tr ∧ pairKey k id
    | .Initiated r1 => r1.Publishable tr
    | .TagState _ _ _ _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Reader k id => exact ⟨ltk_later hle h.1, ltk_later hle h.2.1, h.2.2⟩
    | Tag k id => exact ⟨ltk_later hle h.1, ltk_later hle h.2.1, h.2.2⟩
    | Initiated r1 => exact Bytes.Publishable.mono_fast _ _ _ hle h
    | TagState _ _ _ _ => trivial

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .Alive k t => t = pub "Reader" → ∃ y l j, ActionAt tr.erase l (LAction.user (Action.Challenge y (pub "Tag"))) ∧
        ActionAt tr.erase j (LAction.user (Action.Response k (pub "Reader"))) ∧ l < j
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
  rw [hk.2.1] at hc
  exact Label.not_isCorrupt_secret _ hc

theorem pairKey_unique {k k' id : Bytes} (h : pairKey k id) (h' : pairKey k' id) : k = k' := by
  obtain ⟨p, rfl, hp⟩ := h
  obtain ⟨p', rfl, hp'⟩ := h'
  have := freshAt_inj (hp.symm.trans hp')
  rw [show p = p' by omega]

/-- The attacker cannot build `rot(id, hash)` for a secret `id`. -/
theorem rot_not_pub {tr : ProofTrace} {id hash : Bytes} (hid : ltk id tr) (hz : (rot(id, hash)).Publishable tr) :
    False := by
  rw [hrot] at hz
  exact ltk_not_pub hid (node_args_publishable (by decide) (shape_rot _ _) (by decide) hz id (by simp))

theorem xor_Invariant {tr : ProofTrace} {a b : Bytes} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (xor(a, b)).Invariant tr := by
  rw [xor2]
  exact mkXor_Invariant (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)

theorem actionAt_lt {tr : ProofTrace} {j : Nat} {a : LAction Action} (h : ActionAt tr.erase j a) :
    j < tr.length := by
  obtain ⟨ri, hri, -⟩ := h
  have := Trace.lt_length_of_eventLoggedAt _ _ _ hri
  rw [Trace.length_erase] at this; omega

/-! ## The rules keep the invariant -/

theorem Setup_ok : RuleInvF Setup (fun _ _ => (fun _ => Label.secret, Usage.nothing)) := ⟨by
  rule_split Setup
  all_goals
    have h0 := lift3 hle (hfr 0 (by decide))
    have h1 := lift3 hle (hfr 1 (by decide))
    have hk : ltk (fr[0]) tr' := ⟨h0.1, h0.2.1, h0.2.2, (hpos 0 (by decide)).1⟩
    have hid : ltk (fr[1]) tr' := ⟨h1.1, h1.2.1, h1.2.2, (hpos 1 (by decide)).1⟩
    have hp : pairKey (fr[0]) (fr[1]) := ⟨tr.length - Setup.nFresh + 0, (hpos 0 (by decide)).2,
      by rw [(hpos 1 (by decide)).2]⟩
    exact ⟨hk, hid, hp⟩⟩

theorem reader1_ok : RuleInvF reader1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    rule_split reader1
    all_goals
      have h0 := lift3 hle (hfr 0 (by decide))
      exact pub_label h0.1 h0.2.1⟩

theorem tag1_ok : RuleInvF tag1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  rule_split tag1
  have h1 := hprems (Prem.linear (LFact.In σ.r1)) (by simp [tag1])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Tag σ.k σ.id))) (by simp [tag1])
  simp only [Prem.fact, stateInv_In] at h1
  simp only [Prem.fact, stateInv_user] at h2
  have h2 : ltk σ.k tr ∧ ltk σ.id tr ∧ pairKey σ.k σ.id := h2
  have h0' := lift3 hle (hfr 0 (by decide))
  have hr2 : (tag1.r2 fr).Publishable tr' := pub_label h0'.1 h0'.2.1
  have hk := ltk_later hle h2.1
  have hid := ltk_later hle h2.2.1
  have hr1 := Bytes.Publishable.mono_fast _ _ _ hle h1
  refine tuple_pub (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨hr2, ?_⟩
  have hH : (tag1.hash σ fr).Invariant tr' := by
    show (h(xor(xor(σ.r1, tag1.r2 fr), σ.k))).Invariant tr'
    rw [hh]; exact (hash_publishable (xor_Invariant (xor_Invariant hr1.1 hr2.1) hk.1) trivial trivial).1
  have hz : (rot(σ.id, tag1.hash σ fr)).Invariant tr' := by
    rw [hrot]
    refine node_Invariant_other (shape_rot _ _) ?_
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hid.1
    · exact hH
  rw [hlh]
  exact uhash_publishable role_lh (by decide) hz trivial ⟨fun _ => ⟨tr.length, tag1.r2 fr, σ.id, tag1.hash σ fr,
    actionAt_of_loggedAt hlog (by simp [tag1]), rfl⟩, fun hf => absurd hf (by decide)⟩⟩

theorem reader2_ok : RuleInvF reader2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  rule_intro
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Reader σ.k σ.id))) (by simp [reader2])
  have h3 := hprems (Prem.linear (LFact.In ⟪σ.r2, lh(rot(σ.id, σ.hash))⟫)) (by simp [reader2])
  simp only [Prem.fact, stateInv_user] at h2
  simp only [Prem.fact, stateInv_In] at h3
  have h2 : ltk σ.k tr ∧ ltk σ.id tr ∧ pairKey σ.k σ.id := h2
  have hm := tuple_args_publishable sig_known rfl h3 (by simp) (lh(rot(σ.id, σ.hash))) (by simp)
  rule_split reader2
  · exact fun h => absurd h (pub_ne (by decide))
  · -- the `lh` the reader received was a tag's
    have hm' := hm
    rw [hlh] at hm'
    have ht : tagged (rot(σ.id, σ.hash)) tr.erase := by
      rcases uhash_inv role_lh (by decide) hm' trivial with hz | hp
      · exact (rot_not_pub h2.2.1 hz).elim
      · exact hp.1 rfl
    obtain ⟨j, y, -, -, hC, -⟩ := ht
    have hmi := (Bytes.Publishable.mono_fast _ _ _ hle hm').1
    rw [node_Invariant] at hmi
    have hz := hmi.1 (rot(σ.id, σ.hash)) (by simp)
    rw [hrh]
    exact uhash_publishable role_rh (by decide) hz trivial ⟨fun hf => absurd hf (by decide), fun _ =>
      ⟨tr.length, σ.id, σ.k, actionAt_of_loggedAt hlog (by simp [reader2]), h2.2.2, ⟨σ.hash, rfl⟩,
        y, j, actionAt_later (Trace.erase.mono tr tr' hle) hC, actionAt_lt hC⟩⟩⟩

theorem tag2_ok : RuleInvF tag2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    rule_split tag2
    have h1 := hprems (Prem.linear (LFact.In rh(rot(σ.id, σ.hash)))) (by simp [tag2])
    have h2 := hprems (Prem.persistent (LFact.user (Fact.Tag σ.k σ.id))) (by simp [tag2])
    simp only [Prem.fact, stateInv_In] at h1
    simp only [Prem.fact, stateInv_user] at h2
    have h2 : ltk σ.k tr ∧ ltk σ.id tr ∧ pairKey σ.k σ.id := h2
    intro _
    rw [hrh] at h1
    rcases uhash_inv role_rh (by decide) h1 trivial with hz | hp
    · exact (rot_not_pub h2.2.1 hz).elim
    obtain ⟨j, id', k', hR, hpk, ⟨hash', hz⟩, y, l, hC, hlj⟩ := hp.2 rfl
    rw [hrot, hrot] at hz
    have hid : id' = σ.id := by
      have := (node_inj hz).2
      simp only [List.cons.injEq, and_true] at this
      exact this.1.symm
    have hkk : k' = σ.k := pairKey_unique hpk (hid ▸ h2.2.2)
    exact ⟨y, l, j, hC, hkk ▸ hR, hlj⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, Setup_ok⟩
  · exact ⟨_, reader1_ok⟩
  · exact ⟨_, tag1_ok⟩
  · exact ⟨_, reader2_ok⟩
  · exact ⟨_, tag2_ok⟩

/-! ## The lemma -/

/-- **`recentalive_reader`**, proven with Bob DyLean's methodology: the `rh(rot(id, H))` that the
    tag accepts was a reader's, for the tag's key, after a tag's `Challenge`. -/
theorem recentalive_reader_proof : recentalive_reader := by
  intro tr h _ _ x i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, hall⟩ := act_inv hinv hi
  obtain ⟨y, l, j, hl, hR, hlj⟩ := hall rfl
  rw [Trace.erase_prefix] at hl hR
  exact ⟨y, j, l, (actionAt_prefix hl).2, (actionAt_prefix hR).2, hlj, (actionAt_prefix hR).1⟩

end CHx
