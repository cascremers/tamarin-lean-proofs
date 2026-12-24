/-
  Design document §14 item 38 (D204–D206): `recentalive_reader` of
  `examples/csf26-ac/jcs19-xor-UD/CH07_pair.spthy`, the copy of `CH07` with the user-defined AC
  symbol `xorr` (unit `zeroo`) whose `Running`/`Commit` claims carry the tuple `<k, r1, r2>`
  instead of the sum `k ⊕ r1 ⊕ r2`. The proof is `Distribution/examples/csf26_ac/jcs19_xor_UD/CH07/ACXorCH07Proofs.lean`'s with the
  predicates restated: a tag's `lh(z)` and a reader's `rh(z)` no longer mention `Running` (only
  `recentalive_reader` is proven here, which needs the `Challenge`/`Response` actions), and a
  tag's `z` is `rot(id, h(c)) ⊕ h(c)` for the sum `c = r1 ⊕ r2 ⊕ k` of its own step.
-/
import Distribution.examples.csf26_ac.jcs19_xor_UD.CH07_pair.Theory
import TamarinDyLean.ProtocolProofs.ACXorNormal
import TamarinDyLean.ProtocolProofs.ACProofSetup
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.XorNormal

open DY Tamarin
open Tamarin.Notation

namespace CH07

-- `lh` and `rh` are one-way functions (design document §16, D86)
#tamarin_proof_traces roles [("lh", .hash), ("rh", .hash)]

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-- `z` is a tag's: a tag step at `j` logged `Challenge(y, 'Tag')`, and `z = rot(id, h(c)) ⊕ h(c)`
    (`c` is the step's sum `r1 ⊕ r2 ⊕ k`). -/
def tagged (z : Bytes) (tr : ExecTrace) : Prop :=
  ∃ j c id y, ActionAt tr j (LAction.user (Action.Challenge y (pub "Tag"))) ∧ XGoodU c ∧ XGoodU id ∧
    z = xorr(rot(id, h(c)), h(c))

/-- `k` and `id` come from one step of `Setup`: consecutive fresh values. -/
def pairKey (k id : Bytes) : Prop := ∃ p, k = freshAt p ∧ id = freshAt (p + 1)

/-- `z` is a reader's: a reader step at `j` logged `Eq(h(c), hash)` and `Response(k, 'Reader')`, for
    its `k` and `id`; `z = rot(id, hash) ⊕ hash`; and if its check holds, a tag's `Challenge` came
    before. -/
def readered (z : Bytes) (tr : ExecTrace) : Prop :=
  ∃ j c hash id k, ActionAt tr j (LAction.user (Action.Eq h(c) hash)) ∧
    ActionAt tr j (LAction.user (Action.Response k (pub "Reader"))) ∧ pairKey k id ∧
    XGoodU c ∧ XGoodU id ∧ z = xorr(rot(id, hash), hash) ∧
    (h(c) = hash → ∃ y l, ActionAt tr l (LAction.user (Action.Challenge y (pub "Tag"))) ∧ l < j)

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
    · obtain ⟨j, c, id, y, h1, h3⟩ := h.1 hf
      exact ⟨j, c, id, y, actionAt_later e h1, h3⟩
    · obtain ⟨j, c, hash, id, k, h1, h3, h4, h5, h5', h6, h7⟩ := h.2 hf
      refine ⟨j, c, hash, id, k, actionAt_later e h1, actionAt_later e h3, h4, h5, h5', h6, fun hc => ?_⟩
      obtain ⟨y, l, hl, hlj⟩ := h7 hc
      exact ⟨y, l, actionAt_later e hl, hlj⟩)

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
    | .TagState k r1 r2 hash => hash = h(xorr(xorr(r1, r2), k))
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Reader k id => exact ⟨ltk_later hle h.1, ltk_later hle h.2.1, h.2.2⟩
    | Tag k id => exact ⟨ltk_later hle h.1, ltk_later hle h.2.1, h.2.2⟩
    | Initiated r1 => exact Bytes.Publishable.mono_fast _ _ _ hle h
    | TagState k r1 r2 hash => exact h

instance actInv : ActInv Action where
  inv a _acts tr := match a with
    | .Alive k t => t = pub "Reader" → ∃ a b j, ActionAt tr.erase j (LAction.user (Action.Eq a b)) ∧
        (a = b → ∃ y l, ActionAt tr.erase l (LAction.user (Action.Challenge y (pub "Tag"))) ∧
          ActionAt tr.erase j (LAction.user (Action.Response k (pub "Reader"))) ∧ l < j)
    | _ => True

#tamarin_proof_invariant_ac

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit_ac

theorem hh (x : Bytes) : h(x) = node "h" [x] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hrot (a b : Bytes) : rot(a, b) = node "rot" [a, b] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hlh (x : Bytes) : lh(x) = node "lh" [x] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem hrh (x : Bytes) : rh(x) = node "rh" [x] := TamarinDyLean.app_of_freeSym sig (by decide) _
theorem xor2 (a b : Bytes) : xorr(a, b) = mkXorU [a, b] := app_xorU sig_multiset sig_dh sig_xor sig_ac (by decide) [a, b]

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

/-! ## Sums `rot(id, H) ⊕ H` -/

theorem hZ : ∀ n, sig.hasSym "zeroo" n = true → n = 0 := by
  intro n h
  have hall : (sig.funs.all fun s => s.name != "zeroo" || s.arity == 0) = true := by decide
  obtain ⟨s, hs, hsn⟩ := List.any_eq_true.1 h
  have := List.all_eq_true.1 hall s hs
  simp only [Bool.and_eq_true, beq_iff_eq] at hsn
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
  rcases this with h1 | h1
  · exact absurd hsn.1 h1
  · omega

theorem good (hd : BytesDisjoint) {b : Bytes} (h : IsNormal sig b) : XGoodU b :=
  isNormal_xgoodU hd sig_multiset sig_dh sig_xor sig_ac (by decide) hZ (by decide) h

theorem good_fresh (hd : BytesDisjoint) {b : Bytes} (h : isFresh b = true) : XGoodU b :=
  .atom b (view_none_of_fresh hd h)

theorem good_xor {a b : Bytes} (ga : XGoodU a) (gb : XGoodU b) : XGoodU (xorr(a, b)) := by
  rw [xor2]
  exact mkXor_goodU (by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h
    · rw [h]; exact ga
    · rw [h]; exact gb)

theorem good_h {c : Bytes} (gc : XGoodU c) : XGoodU (h(c)) := by
  rw [hh]
  exact .app "h" [c] (by decide) (by decide) (by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rw [hy]; exact gc)

theorem good_rot {a b : Bytes} (ga : XGoodU a) (gb : XGoodU b) : XGoodU (rot(a, b)) := by
  rw [hrot]
  exact .app "rot" [a, b] (by decide) (by decide) (by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with h | h
    · rw [h]; exact ga
    · rw [h]; exact gb)

theorem xa_h (c : Bytes) : XAtomU (h(c)) := by rw [hh]; exact xorArgs_nodeU (by decide) (by decide)
theorem xa_rot (a b : Bytes) : XAtomU (rot(a, b)) := by rw [hrot]; exact xorArgs_nodeU (by decide) (by decide)

theorem rot_ne_h (a b c : Bytes) : rot(a, b) ≠ h(c) := by
  rw [hrot, hh]; intro he; exact absurd (node_inj he).1 (by decide)

/-- **A sum `rot(id, h(c)) ⊕ h(c)` determines `id` and `c`.** -/
theorem rot_sum_inj {id id' c c' : Bytes} (gid : XGoodU id) (gid' : XGoodU id') (gc : XGoodU c) (gc' : XGoodU c')
    (he : xorr(rot(id, h(c)), h(c)) = xorr(rot(id', h(c')), h(c'))) : id = id' ∧ c = c' := by
  rw [xor2, xor2] at he
  rcases xor2_eq_xor2_xU (good_rot gid (good_h gc)) (good_h gc) (good_rot gid' (good_h gc')) (good_h gc')
      (xa_rot _ _) (xa_h _) (xa_rot _ _) (xa_h _) (rot_ne_h _ _ _) he with ⟨e1, -⟩ | ⟨e1, -⟩
  · rw [hrot, hrot] at e1
    obtain ⟨-, e⟩ := node_inj e1
    simp only [List.cons.injEq, and_true] at e
    rw [hh, hh] at e
    exact ⟨e.1, by simpa using (node_inj e.2).2⟩
  · exact absurd e1 (rot_ne_h _ _ _)

/-- An element that occurs an odd number of times in a publishable `xorr`-sum is publishable
    (`pub_of_count` for `xorr`: `acArgs_publishable`). -/
theorem pub_of_countU {tr : ProofTrace} {v x : Bytes} (hv : v.Publishable tr)
    (h : (xorArgsU v).count x % 2 = 1) : x.Publishable tr := by
  obtain ⟨-, hres, hrole, hpriv, -⟩ := sig_knownAC.of_mem (show xorrSym ∈ sig.ac by simp [sig_ac, xorrSym])
  have := acArgs_publishable (s := xorrSym) hres hrole hpriv hv x
  rw [acArgs_xorr] at this
  exact this (List.count_pos_iff.1 (by omega))

/-- The attacker cannot build `rot(id, h(c)) ⊕ h(c)` for a secret `id`: it holds `rot(id, h(c))` once. -/
theorem rot_sum_not_pub {tr : ProofTrace} {id c : Bytes} (hid : ltk id tr) (gid : XGoodU id) (gc : XGoodU c)
    (hz : (xorr(rot(id, h(c)), h(c))).Publishable tr) : False := by
  rw [xor2] at hz
  have hcnt : (xorArgsU (mkXorU [rot(id, h(c)), h(c)])).count (rot(id, h(c))) % 2 = 1 := by
    rw [count_xor2_xU (good_rot gid (good_h gc)) (good_h gc) (xa_rot _ _) (xa_h _)]
    have hne : h(c) ≠ rot(id, h(c)) := fun e => rot_ne_h _ _ _ e.symm
    simp [hne]
  have hr := pub_of_countU hz hcnt
  rw [hrot] at hr
  exact ltk_not_pub hid (node_args_publishable (by decide) (shape_rot _ _) (by decide) hr id (by simp))

theorem xor_Invariant {tr : ProofTrace} {a b : Bytes} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (xorr(a, b)).Invariant tr := by
  rw [xor2]
  rw [← mkAC_xorr]
  obtain ⟨hunit, hres, hrole, hpriv, -⟩ := sig_knownAC.of_mem (show xorrSym ∈ sig.ac by simp [sig_ac, xorrSym])
  exact mkAC_Invariant hres hrole hpriv hunit (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)

/-! ## The rules keep the invariant -/

theorem Setup_ok : RuleInvF Setup (fun _ _ => (fun _ => Label.secret, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ _
  refine ⟨by simp [eventInv_mkInstance, Setup, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [Setup]⟩⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have h1 := lift3 hle (hfr 1 (by decide))
  have hk : ltk (fr[0]) tr' := ⟨h0.1, h0.2.1, h0.2.2, (hpos 0 (by decide)).1⟩
  have hid : ltk (fr[1]) tr' := ⟨h1.1, h1.2.1, h1.2.2, (hpos 1 (by decide)).1⟩
  have hp : pairKey (fr[0]) (fr[1]) := ⟨tr.length - Setup.nFresh + 0, (hpos 0 (by decide)).2,
    by rw [(hpos 1 (by decide)).2]⟩
  intro c hc
  simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨hk, hid, hp⟩
  · exact ⟨hk, hid, hp⟩⟩

theorem reader1_ok : RuleInvF reader1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr _ _ hfr _ _
    refine ⟨by simp [eventInv_mkInstance, reader1, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
    · intro c hc
      simp only [reader1, List.mem_singleton] at hc
      subst hc
      have h0 := lift3 hle (hfr 0 (by decide))
      exact pub_label h0.1 h0.2.1
    · intro o ho
      simp only [reader1, List.mem_singleton] at ho
      subst ho
      have h0 := lift3 hle (hfr 0 (by decide))
      exact pub_label h0.1 h0.2.1⟩

theorem tag1_ok : RuleInvF tag1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ hfr hpos _ hprems
  have h1 := hprems (Prem.linear (LFact.In σ.r1)) (by simp [tag1])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Tag σ.k σ.id))) (by simp [tag1])
  simp only [Prem.fact, stateInv_In] at h1
  simp only [Prem.fact, stateInv_user] at h2
  have h2 : ltk σ.k tr ∧ ltk σ.id tr ∧ pairKey σ.k σ.id := h2
  have h0 := hfr 0 (by decide)
  have hd := bytes_disjoint
  refine ⟨by simp [eventInv_mkInstance, tag1, ActInv.inv], fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [tag1, List.mem_singleton] at hc
    subst hc
    rfl
  · intro o ho
    simp only [tag1, List.mem_singleton] at ho
    subst ho
    have h0' := lift3 hle h0
    have hr2 : (tag1.r2 fr).Publishable tr' := pub_label h0'.1 h0'.2.1
    have hk := ltk_later hle h2.1
    have hid := ltk_later hle h2.2.1
    have hr1 := Bytes.Publishable.mono_fast _ _ _ hle h1
    have gr1 := good hd hwf.1
    have gr2 := good_fresh hd (hpos 0 (by decide)).1
    have gk := good_fresh hd hwf.2.1
    have gid := good_fresh hd hwf.2.2
    refine tuple_pub (by simp) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨hr2, ?_⟩
    have hc : (xorr(xorr(σ.r1, tag1.r2 fr), σ.k)).Invariant tr' :=
      xor_Invariant (xor_Invariant hr1.1 hr2.1) hk.1
    have hH : (h(xorr(xorr(σ.r1, tag1.r2 fr), σ.k))).Invariant tr' := by
      rw [hh]; exact (hash_publishable hc trivial trivial).1
    have hz : (xorr(rot(σ.id, tag1.hash σ fr), tag1.hash σ fr)).Invariant tr' := by
      refine xor_Invariant ?_ hH
      rw [hrot]
      refine node_Invariant_other (shape_rot _ _) ?_
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hid.1
      · exact hH
    rw [hlh]
    refine uhash_publishable role_lh (by decide) hz trivial ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
    exact ⟨tr.length, xorr(xorr(σ.r1, tag1.r2 fr), σ.k), σ.id, tag1.r2 fr,
      actionAt_of_loggedAt hlog (by simp [tag1]), good_xor (good_xor gr1 gr2) gk, gid, rfl⟩⟩

theorem actionAt_lt {tr : ProofTrace} {j : Nat} {a : LAction Action} (h : ActionAt tr.erase j a) :
    j < tr.length := by
  obtain ⟨ri, hri, -⟩ := h
  have := Trace.lt_length_of_eventLoggedAt _ _ _ hri
  rw [Trace.length_erase] at this; omega

/-- **The core of the reader's side**: when the reader's check holds, the `lh(z)` it received was a
    tag's, so a tag logged a `Challenge`. -/
theorem reader_core {tr : ProofTrace} {id r1 r2 k : Bytes} (hid : ltk id tr)
    (gid : XGoodU id) (gc : XGoodU (xorr(xorr(r1, r2), k)))
    (hm : (lh(xorr(rot(id, h(xorr(xorr(r1, r2), k))), h(xorr(xorr(r1, r2), k))))).Publishable tr) :
    ∃ j y, ActionAt tr.erase j (LAction.user (Action.Challenge y (pub "Tag"))) := by
  rw [hlh] at hm
  rcases uhash_inv role_lh (by decide) hm trivial with hz | hp
  · exact (rot_sum_not_pub hid gid gc hz).elim
  · obtain ⟨j, -, -, y, hC, -⟩ := hp.1 rfl
    exact ⟨j, y, hC⟩

theorem reader2_ok : RuleInvF reader2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.user (Fact.Initiated σ.r1))) (by simp [reader2])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Reader σ.k σ.id))) (by simp [reader2])
  have h3 := hprems (Prem.linear (LFact.In ⟪σ.r2, lh(xorr(rot(σ.id, σ.hash), σ.hash))⟫)) (by simp [reader2])
  simp only [Prem.fact, stateInv_user] at h1 h2
  simp only [Prem.fact, stateInv_In] at h3
  have h2 : ltk σ.k tr ∧ ltk σ.id tr ∧ pairKey σ.k σ.id := h2
  have hd := bytes_disjoint
  have gr1 := good_fresh hd hwf.1
  have gk := good_fresh hd hwf.2.1
  have gid := good_fresh hd hwf.2.2.1
  have gr2 := good hd hwf.2.2.2.1
  have gc : XGoodU (xorr(xorr(σ.r1, σ.r2), σ.k)) := good_xor (good_xor gr1 gr2) gk
  have hm := tuple_args_publishableAC sig_knownAC rfl h3 (by simp) (lh(xorr(rot(σ.id, σ.hash), σ.hash))) (by simp)
  -- the reader's check, when it holds
  have core : h(xorr(xorr(σ.r1, σ.r2), σ.k)) = σ.hash → ∃ j y,
      ActionAt tr.erase j (LAction.user (Action.Challenge y (pub "Tag"))) := by
    intro he
    rw [← he] at hm
    exact reader_core h2.2.1 gid gc hm
  refine ⟨?_, fun tr' hle _ hlog => ⟨by simp [reader2], ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reader2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact fun h => absurd h (pub_ne (by decide))
    · trivial
    · trivial
    · trivial
    · trivial
  · intro o ho
    simp only [reader2, List.mem_singleton] at ho
    subst ho
    have hmi := (Bytes.Publishable.mono_fast _ _ _ hle hm).1
    rw [hlh, node_Invariant] at hmi
    have hz := hmi.1 (xorr(rot(σ.id, σ.hash), σ.hash)) (by simp)
    rw [hrh]
    refine uhash_publishable role_rh (by decide) hz trivial ⟨fun hf => absurd hf (by decide), fun _ => ?_⟩
    refine ⟨tr.length, xorr(xorr(σ.r1, σ.r2), σ.k), σ.hash, σ.id, σ.k,
      actionAt_of_loggedAt hlog (by simp [reader2]), actionAt_of_loggedAt hlog (by simp [reader2]),
      h2.2.2, gc, gid, rfl, fun he => ?_⟩
    obtain ⟨j, y, hC⟩ := core he
    exact ⟨y, j, actionAt_later (Trace.erase.mono tr tr' hle) hC, actionAt_lt hC⟩⟩

theorem tag2_ok : RuleInvF tag2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr hwf _ _ _ hprems
    have h1 := hprems (Prem.linear (LFact.In rh(xorr(rot(σ.id, σ.hash), σ.hash)))) (by simp [tag2])
    have h2 := hprems (Prem.persistent (LFact.user (Fact.Tag σ.k σ.id))) (by simp [tag2])
    have h3 := hprems (Prem.linear (LFact.user (Fact.TagState σ.k σ.r1 σ.r2 σ.hash))) (by simp [tag2])
    simp only [Prem.fact, stateInv_In] at h1
    simp only [Prem.fact, stateInv_user] at h2 h3
    have h2 : ltk σ.k tr ∧ ltk σ.id tr ∧ pairKey σ.k σ.id := h2
    have h3 : σ.hash = h(xorr(xorr(σ.r1, σ.r2), σ.k)) := h3
    have hd := bytes_disjoint
    have gid := good_fresh hd hwf.1
    have gk := good_fresh hd hwf.2.2.1
    have gr1 := good hd hwf.2.2.2.1
    have gr2 := good_fresh hd hwf.2.2.2.2
    have gc : XGoodU (xorr(xorr(σ.r1, σ.r2), σ.k)) := good_xor (good_xor gr1 gr2) gk
    rw [hrh, h3] at h1
    rcases uhash_inv role_rh (by decide) h1 trivial with hz | hp
    · exact (rot_sum_not_pub h2.2.1 gid gc hz).elim
    obtain ⟨j, c, hash, id', k', hE, hResp, hpk, gc', gid', hz, hrec⟩ := hp.2 rfl
    -- when the reader's check holds, the reader's identity is the tag's
    have agree : h(c) = hash → id' = σ.id := by
      intro he
      rw [← he] at hz
      exact (rot_sum_inj gid gid' gc gc' hz).1.symm
    refine ⟨?_, fun _ _ _ _ => ⟨by simp [tag2], by simp [tag2]⟩⟩
    rw [eventInv_mkInstance]
    intro a ha
    simp only [tag2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · intro _
      refine ⟨h(c), hash, j, hE, fun he => ?_⟩
      obtain ⟨y, l, hl, hlj⟩ := hrec he
      have e1 := agree he
      have hkk : k' = σ.k := pairKey_unique hpk (e1 ▸ h2.2.2)
      exact ⟨y, l, hl, hkk ▸ hResp, hlj⟩
    · trivial⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, Setup_ok⟩
  · exact ⟨_, reader1_ok⟩
  · exact ⟨_, tag1_ok⟩
  · exact ⟨_, reader2_ok⟩
  · exact ⟨_, tag2_ok⟩

/-! ## The lemmas -/

/-- The equality restriction holds for every `Eq` of the trace. -/
theorem eq_holds {tr : ExecTrace} (hres : Restrictions tr) {a b : Bytes} {j : Nat}
    (h : ActionAt tr j (LAction.user (Action.Eq a b))) : a = b := hres.1 a b j h

/-- **`recentalive_reader`**, proven with Bob DyLean's methodology: the `rh(z)` that the tag accepts
    was a reader's (`rot(id, H)` is secret), whose check held (a restriction), so a tag's
    `Challenge` came before the reader's `Response`, with the tag's key. -/
theorem recentalive_reader_proof : recentalive_reader := by
  intro tr h _ hres x i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, hall⟩ := act_inv hinv hi
  obtain ⟨a, b, j, hj, himp⟩ := hall rfl
  rw [Trace.erase_prefix] at hj
  obtain ⟨y, l, hl, hR, hlj⟩ := himp (eq_holds hres (actionAt_prefix hj).2)
  rw [Trace.erase_prefix] at hl hR
  exact ⟨y, j, l, (actionAt_prefix hl).2, (actionAt_prefix hR).2, hlj, (actionAt_prefix hR).1⟩

end CH07
