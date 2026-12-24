/-
  Design document §16 (D63): `keaplus_initiator_key` and `keaplus_responder_key` of
  `examples/csf12/KEA_plus_KCI_hwPFS.spthy` (KEA+ with key-compromise impersonation and a half of
  weak perfect forward secrecy: the peer's long-term key may be revealed after the test session if
  a partner exists, but not both agents' keys), proven with Bob DyLean's methodology.

  The lemmas assume that every agent registered at most one key, so an agent has one key (D62).
  Without a reveal of the peer's key, the proof of `KEA_plus_KI_KCI` applies (`init_core`,
  `resp_core`). With one, there is a partner, whose half-key fixes the test's received one: the
  component with the partner's exponent and the actor's key is secret, and a revealed session with
  the test's key is the test session or the partner.

  Proven for this theory, not assumed (`#tamarin_disjointness`, D70): `BytesDisjoint` (design document §17, item 2).
-/
import Distribution.examples.csf12.KEA_plus_KCI_hwPFS.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.DHNormal

open DY Tamarin
open Tamarin.Notation

namespace KEA_plus_KCI_hwPFS

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and the messages -/

/-- The label of `A`'s long-term keys: corrupt once `LtkRev(A)` is logged. -/
def ltkLabel (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.LtkRev A))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ltkUsage (A : Bytes) : Usage := { type := "KEALtk", tag := "", data := some A }

/-- The label of an ephemeral exponent: corrupt once `EphkRev` of it is logged. -/
def ephLabel (e : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.EphkRev e))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ephUsage : Usage := { type := "KEAEph", tag := "", data := none }

/-- The session `tid` derived the key `k`, at `j`. -/
def derived (tr : ExecTrace) (j : Nat) (tid k : Bytes) : Prop :=
  (∃ I R a b, ActionAt tr j (LAction.user (Action.SidI_2 tid I R a b k))) ∨
    ∃ I R a b, ActionAt tr j (LAction.user (Action.SidR_1 tid I R a b k))

theorem derived_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {j : Nat} {tid k : Bytes}
    (h : derived tr1 j tid k) : derived tr2 j tid k := by
  rcases h with ⟨I, R, a, b, h⟩ | ⟨I, R, a, b, h⟩
  · exact .inl ⟨I, R, a, b, actionAt_later hle h⟩
  · exact .inr ⟨I, R, a, b, actionAt_later hle h⟩

/-- Corrupt once a session that derived the key `k` revealed it. -/
def revLabel (k : Bytes) : Label where
  IsCorrupt tr := ∃ tid i j, ActionAt tr i (LAction.user (Action.SesskRev tid)) ∧ derived tr j tid k
  isCorrupt_mono _ _ hle := fun ⟨tid, i, j, hi, hj⟩ => ⟨tid, i, j, actionAt_later hle hi, derived_later hle hj⟩

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := False
  hashPred _ _ := False
  hashLabel x := revLabel (node "h" [x])

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by intro _ _ _ _ _ _ _ _ h; exact h

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- A long-term key of `A`: its label and usage. -/
def ltkOk (l A : Bytes) (tr : ProofTrace) : Prop :=
  l.Invariant tr ∧ l.label tr = ltkLabel A ∧ l.HasUsage (ltkUsage A) tr

/-- An ephemeral exponent: its label and usage. -/
def ephOk (e : Bytes) (tr : ProofTrace) : Prop :=
  e.Invariant tr ∧ e.label tr = ephLabel e ∧ e.HasUsage ephUsage tr

/-- `l` is the key of a registration of `A`: the fresh value just before a `RegKey(A)` event (D62). -/
def regOk (l A : Bytes) (tr : ExecTrace) : Prop :=
  ∃ j, ActionAt tr j (LAction.user (Action.RegKey A)) ∧ l = freshAt (j - 1)

theorem regOk_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {l A : Bytes} (h : regOk l A tr1) :
    regOk l A tr2 :=
  let ⟨j, hj, he⟩ := h; ⟨j, actionAt_later hle hj, he⟩

/-- An initiator's session `tid` received `Y` and derived `k = h(<Y^lkI, (g^lkR)^tid, I, R>)`. -/
def accI (tid I R hkI Y k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ hkI = pub "g" ^ₜ tid ∧ ephOk tid tr ∧ isFresh tid = true ∧ IsNormal sig Y ∧
    Y.Publishable tr ∧ ∃ lkI lkR, isFresh lkI = true ∧ isFresh lkR = true ∧ ltkOk lkI I tr ∧ ltkOk lkR R tr ∧
      regOk lkI I tr.erase ∧ regOk lkR R tr.erase ∧
      k = h(⟪Y ^ₜ lkI, (pub "g" ^ₜ lkR) ^ₜ tid, I, R⟫)

/-- A responder's session `tid` received `X` and derived `k = h(<(g^lkI)^tid, X^lkR, I, R>)`. -/
def accR (tid I R X hkR k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ hkR = pub "g" ^ₜ tid ∧ ephOk tid tr ∧ isFresh tid = true ∧ IsNormal sig X ∧
    X.Publishable tr ∧ ∃ lkI lkR, isFresh lkI = true ∧ isFresh lkR = true ∧ ltkOk lkI I tr ∧ ltkOk lkR R tr ∧
      regOk lkI I tr.erase ∧ regOk lkR R tr.erase ∧
      k = h(⟪(pub "g" ^ₜ lkI) ^ₜ tid, X ^ₜ lkR, I, R⟫)

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk A l => ltkOk l A tr ∧ regOk l A tr.erase
    | .Pk A p => ∃ l, p = pub "g" ^ₜ l ∧ ltkOk l A tr ∧ regOk l A tr.erase
    | .Init_1 e I _ l hk => (ltkOk l I tr ∧ regOk l I tr.erase) ∧ hk = pub "g" ^ₜ e ∧ ephOk e tr
    | .Ephk e => ephOk e tr
    | .Sessk tid k => k.Invariant tr ∧ (∃ x, k = node "h" [x]) ∧ ∃ j, derived tr.erase j tid k
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono tr1 tr2 hle
    cases f with
    | Ltk A l => exact ⟨lift3 hle h.1, regOk_later he h.2⟩
    | Pk A p => obtain ⟨l, rfl, h, hr⟩ := h; exact ⟨l, rfl, lift3 hle h, regOk_later he hr⟩
    | Init_1 e I R l hk => exact ⟨⟨lift3 hle h.1.1, regOk_later he h.1.2⟩, h.2.1, lift3 hle h.2.2⟩
    | Ephk e => exact lift3 hle h
    | Sessk tid k =>
      obtain ⟨hk, hx, j, hj⟩ := h
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, hx, j, derived_later he hj⟩

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .SidI_1 tid _ _ hk => hk = pub "g" ^ₜ tid ∧ ephOk tid tr ∧ isFresh tid = true
    | .SidI_2 tid I R hkI Y k => accI tid I R hkI Y k tr
    | .SidR_1 tid I R X hkR k => accR tid I R X hkR k tr
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit
/-! ## Messages and Diffie-Hellman values -/

theorem eh (xs : List Bytes) : app sig "h" xs = node "h" xs := app_reserved sig_known rfl (by decide) (by decide)
theorem ex (x e : Bytes) : x ^ₜ e = mkExp x e := app_exp rfl x e

theorem ltk_ne : ∀ {A : Bytes}, ltkUsage A ≠ Usage.nothing := by intro A; simp [ltkUsage, Usage.nothing]
theorem eph_ne : ephUsage ≠ Usage.nothing := by simp [ephUsage, Usage.nothing]

theorem gx_eq (hbd : BytesDisjoint) {x : Bytes} (hx : x.view? AppF = none) :
    pub "g" ^ₜ x = node "exp" [pub "g", x] := by
  rw [ex]; exact mkExp_atom (hbd.app_lit _) (ne_one_of_view hx)

theorem gx_inj (hbd : BytesDisjoint) {x x' : Bytes} (hx : x.view? AppF = none) (hx' : x'.view? AppF = none)
    (h : pub "g" ^ₜ x = pub "g" ^ₜ x') : x = x' := by
  rw [gx_eq hbd hx, gx_eq hbd hx'] at h
  have := (node_inj h).2
  simp only [List.cons.injEq, and_true, true_and] at this
  exact this

/-- `g^l` is publishable for a key `l` with an exact usage, or itself publishable. -/
theorem gx_publishable (hbd : BytesDisjoint) {l : Bytes} {L : Label} {u : Usage} {tr : ProofTrace}
    (h : l.Invariant tr ∧ l.label tr = L ∧ l.HasUsage u tr) (hu : u ≠ Usage.nothing) :
    (pub "g" ^ₜ l).Publishable tr := by
  rcases h.2.2 with hu' | hp
  · have hlv := view_of_usage hu' hu
    rw [gx_eq hbd hlv]
    exact exp_atom_publishable (pub_publishable "g" tr) h.1 (dhFactors_of_none hlv)
  · rw [ex]; exact mkExp_publishable (dhDropAt_default (fun _ => rfl) tr) (pub_publishable "g" tr) ⟨h.1, hp⟩

/-- `(g^a)^b = g^(a*b)` for atoms. -/
theorem dhOf_eq (hbd : BytesDisjoint) {a b : Bytes} (ha : a.view? AppF = none) (hb : b.view? AppF = none) :
    (pub "g" ^ₜ a) ^ₜ b = node "exp" [pub "g", mkMult [a, b]] := by
  obtain ⟨x, y, hM⟩ := mult_node_of_atoms ha hb
  rw [gx_eq hbd ha, ex, mkExp_exp (ne_one_of_view hb) (by rw [hM]; exact node_ne_one_of (by decide))]

/-- `(g^l)^x = (g^l)^y` gives `x = y`, for atoms. -/
theorem dh_right_inj (hbd : BytesDisjoint) {l x y : Bytes} (hl : l.view? AppF = none) (hx : x.view? AppF = none)
    (hy : y.view? AppF = none)
    (h : (pub "g" ^ₜ l) ^ₜ x = (pub "g" ^ₜ l) ^ₜ y) :
    x = y := by
  rw [dhOf_eq hbd hl hx, dhOf_eq hbd hl hy] at h
  have h' := (node_inj h).2
  simp only [List.cons.injEq, true_and, and_true] at h'
  rw [mkMult_comm l x, mkMult_comm l y] at h'
  have := mkMult_cancel h'
  rwa [mkMult_atom (dhFactors_of_none hx), mkMult_atom (dhFactors_of_none hy)] at this

/-- A received half-key `X` with `X^l = (g^l)^e` is `g^e` (D59). -/
theorem half_key (hbd : BytesDisjoint) {X l e : Bytes} (hX : IsNormal sig X) (hl : l.view? AppF = none)
    (he : e.view? AppF = none) (h : X ^ₜ l = (pub "g" ^ₜ l) ^ₜ e) :
    X = pub "g" ^ₜ e := by
  rw [dhOf_eq hbd hl he, ex] at h
  rw [exp_half_key (isNormal_dhc hbd sig_known rfl rfl hX) hl he h, gx_eq hbd he]

/-- Two session keys are equal only with equal components. -/
theorem key_inj {xs ys : List Bytes} (hl : xs.length = ys.length)
    (h : node "h" [tuple sig xs] = h(tuple sig ys)) : xs = ys := by
  rw [eh] at h
  have h' := (node_inj h).2
  simp only [List.cons.injEq, and_true] at h'
  exact tuple_inj sig_known rfl hl h'

theorem dhOf_Invariant {a b : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (a ^ₜ b).Invariant tr := by
  rw [ex]; exact mkExp_Invariant ha hb

/-- A corrupt `(g^y)^x`: one of the two keys is corrupt (counted with multiplicity). -/
theorem dh_corrupt (hbd : BytesDisjoint) {x y : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (hx : x.view? AppF = none) (hy : y.view? AppF = none)
    (h : (((pub "g" ^ₜ y) ^ₜ x).label tr).IsCorrupt trL) :
    (x.label tr).IsCorrupt trL ∨ (y.label tr).IsCorrupt trL := by
  rw [dhOf_eq hbd hy hx] at h
  exact exp_mult_corrupt (dhFactors_of_none hx) (dhFactors_of_none hy) h

theorem hash_Invariant {x : Bytes} {tr : ProofTrace} (hx : x.Invariant tr) : (node "h" [x]).Invariant tr :=
  (node_Invariant "h" [x] tr).2 ⟨by simpa using hx, by rw [shape_hash_eq]; intro h; exact h.elim⟩

theorem hash_label (x : Bytes) (tr : ProofTrace) :
    (node "h" [x]).label tr = ((Label.ofProp (AppPreds.commit (x.usage tr))).join (x.label tr)).join
      (revLabel (node "h" [x])) := by
  rw [node_label]
  unfold labelRule
  rw [if_neg (by decide)]
  rfl

/-- `g^x = g^l` for an atom `x` gives `x = l`. -/
theorem gx_left (hbd : BytesDisjoint) {x l : Bytes} (hx : x.view? AppF = none)
    (h : pub "g" ^ₜ x = pub "g" ^ₜ l) : x = l := by
  have hg : (pub "g").view? AppF = none := hbd.app_lit _
  rw [gx_eq hbd hx, ex] at h
  by_cases hl : l = node "one" []
  · subst hl
    unfold mkExp at h
    simp only [↓reduceIte] at h
    have := congrArg (fun b => b.view? AppF) h
    simp only [view_node, hg] at this
    cases this
  · rw [mkExp_atom hg hl] at h
    have := (node_inj h).2
    simpa using this

/-! ## The rules keep the invariant -/

theorem generate_ok (hbd : BytesDisjoint) :
    RuleInvF generate_ltk (fun σ _ => (fun _ => ltkLabel σ.A, ltkUsage σ.A)) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ _
  refine ⟨by simp [eventInv_mkInstance, generate_ltk, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have h0 : ltkOk fr[0] σ.A tr' := lift3 hle (hfr 0 (by decide))
  have hr : regOk fr[0] σ.A tr'.erase :=
    ⟨tr.length, actionAt_of_loggedAt hlog (by simp [generate_ltk]), by rw [(hpos 0 (by decide)).2]; rfl⟩
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [generate_ltk, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨h0, hr⟩
    · exact ⟨fr[0], rfl, h0, hr⟩
  · intro m hm
    simp only [generate_ltk, List.mem_singleton] at hm
    subst hm
    exact gx_publishable hbd h0 ltk_ne⟩

theorem init1_ok (hbd : BytesDisjoint) : RuleInvF Init_1 (fun _ _ => (fun v => ephLabel v, ephUsage)) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ hprems
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.I σ.lkI))) (by simp [Init_1])
  simp only [Prem.fact, stateInv_user] at hp
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Init_1, List.mem_singleton] at ha
    subst ha
    exact ⟨rfl, hfr 0 (by decide), (hpos 0 (by decide)).1⟩
  intro tr' hle _ _
  have he : ephOk fr[0] tr' := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Init_1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨⟨lift3 hle hp.1, regOk_later (Trace.erase.mono _ _ hle) hp.2⟩, rfl, he⟩
    · exact he
  · intro m hm
    simp only [Init_1, List.mem_singleton] at hm
    subst hm
    exact gx_publishable hbd he eph_ne⟩

theorem init2_ok (hbd : BytesDisjoint) : RuleInv Init_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  obtain ⟨hef, hI, hR, hIf, -, hYn, hRf⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.user (Fact.Init_1 σ.ekI σ.I σ.R σ.lkI σ.hkI))) (by simp [Init_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨⟨hl, hlr⟩, hhk, he⟩ := h1
  have h2 := hprems (Prem.linear (LFact.In σ.Y)) (by simp [Init_2])
  simp only [Prem.fact, stateInv_In] at h2
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.R (pub "g" ^ₜ (σ.lkR))))) (by simp [Init_2])
  simp only [Prem.fact, stateInv_user] at h3
  obtain ⟨l, hpk, hrl, hrr⟩ := h3
  obtain rfl := gx_left hbd (view_of_fresh hbd hRf) hpk
  have hx : ⟪(σ.Y) ^ₜ (σ.lkI), (pub "g" ^ₜ (σ.lkR)) ^ₜ (σ.ekI), σ.I,
      σ.R⟫.Invariant tr :=
    tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨dhOf_Invariant h2.1 hl.1, dhOf_Invariant (gx_publishable hbd hrl ltk_ne).1 he.1,
        (isPub_publishable hI tr).1, (isPub_publishable hR tr).1⟩)
  have hk : h(⟪(σ.Y) ^ₜ (σ.lkI), (pub "g" ^ₜ (σ.lkR)) ^ₜ (σ.ekI),
      σ.I, σ.R⟫).Invariant tr := by
    rw [eh]; exact hash_Invariant hx
  have hacc : accI σ.ekI σ.I σ.R σ.hkI σ.Y h(⟪(σ.Y) ^ₜ (σ.lkI),
      (pub "g" ^ₜ (σ.lkR)) ^ₜ (σ.ekI), σ.I, σ.R⟫) tr :=
    ⟨hk, hhk, he, hef, hYn, h2, σ.lkI, σ.lkR, hIf, hRf, hl, hrl, hlr, hrr, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Init_2, List.mem_singleton] at ha
    subst ha
    exact hacc
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog (a := Action.SidI_2 σ.ekI σ.I σ.R σ.hkI σ.Y
    h(⟪(σ.Y) ^ₜ (σ.lkI), (pub "g" ^ₜ (σ.lkR)) ^ₜ (σ.ekI),
      σ.I, σ.R⟫)) (List.mem_singleton.2 rfl)
  refine ⟨?_, by simp [Init_2]⟩
  intro c hc
  simp only [Init_2, List.mem_singleton] at hc
  subst hc
  exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, eh _⟩, j, .inl ⟨_, _, _, _, hj⟩⟩⟩

theorem resp1_ok (hbd : BytesDisjoint) : RuleInvF Resp_1 (fun _ _ => (fun v => ephLabel v, ephUsage)) := ⟨by
  intro σ hs fr tr hwf _ hfr hfresh _ hprems
  obtain ⟨hXn, hR, hRf, hI, hIf⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.In σ.X)) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_In] at h1
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.R σ.lkR))) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_user] at h2
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.I (pub "g" ^ₜ (σ.lkI))))) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_user] at h3
  obtain ⟨h2, h2r⟩ := h2
  obtain ⟨l, hpk, hil, hir⟩ := h3
  obtain rfl := gx_left hbd (view_of_fresh hbd hIf) hpk
  have he : ephOk fr[0] tr := hfr 0 (by decide)
  have hgy := gx_publishable hbd he eph_ne
  have hx : ⟪(pub "g" ^ₜ (σ.lkI)) ^ₜ (fr[0]), (σ.X) ^ₜ (σ.lkR), σ.I,
      σ.R⟫.Invariant tr :=
    tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨dhOf_Invariant (gx_publishable hbd hil ltk_ne).1 he.1, dhOf_Invariant h1.1 h2.1,
        (isPub_publishable hI tr).1, (isPub_publishable hR tr).1⟩)
  have hk : h(⟪(pub "g" ^ₜ (σ.lkI)) ^ₜ (fr[0]),
      (σ.X) ^ₜ (σ.lkR), σ.I, σ.R⟫).Invariant tr := by
    rw [eh]; exact hash_Invariant hx
  have hacc : accR fr[0] σ.I σ.R σ.X (pub "g" ^ₜ (fr[0])) h(tuple sig
      [(pub "g" ^ₜ (σ.lkI)) ^ₜ (fr[0]), (σ.X) ^ₜ (σ.lkR), σ.I, σ.R]) tr :=
    ⟨hk, rfl, he, (hfresh 0 (by decide)).1, hXn, h1, σ.lkI, σ.lkR, hIf, hRf, hil, h2, hir, h2r, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Resp_1, List.mem_singleton] at ha
    subst ha
    exact hacc
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionAt_of_logged ⟨_, hlog⟩ (a := Action.SidR_1 fr[0] σ.I σ.R σ.X (pub "g" ^ₜ (fr[0]))
    h(⟪(pub "g" ^ₜ (σ.lkI)) ^ₜ (fr[0]), (σ.X) ^ₜ (σ.lkR),
      σ.I, σ.R⟫)) (List.mem_singleton.2 rfl)
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Resp_1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact lift3 hle he
    · exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, eh _⟩, j, .inr ⟨_, _, _, _, hj⟩⟩
  · intro m hm
    simp only [Resp_1, List.mem_singleton] at hm
    subst hm
    exact Bytes.Publishable.mono_fast _ _ _ hle hgy⟩

theorem sessk_ok : RuleInv Sessk_reveal (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Sessk σ.tid σ.k))) (by simp [Sessk_reveal])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨hk, ⟨x, hkx⟩, j, hj⟩ := h
  refine ⟨by simp [eventInv_mkInstance, Sessk_reveal, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Sessk_reveal], ?_⟩
  intro m hm
  simp only [Sessk_reveal, List.mem_singleton] at hm
  subst hm
  refine ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ?_⟩
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.SesskRev σ.tid) (by simp [Sessk_reveal])
  have he := Trace.erase.mono tr tr' hle
  rw [hkx, hash_label]
  intro trL hleL _
  simp only [Label.isCorrupt_join]
  right
  rw [← hkx]
  exact ⟨σ.tid, i, j, actionAt_later hleL hi, derived_later hleL (derived_later he hj)⟩⟩

theorem ephk_ok : RuleInv Ephk_reveal (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Ephk σ.ekI))) (by simp [Ephk_reveal])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨hl, hlab, -⟩ := h
  refine ⟨by simp [eventInv_mkInstance, Ephk_reveal, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  refine ⟨by simp [Ephk_reveal], ?_⟩
  intro m hm
  simp only [Ephk_reveal, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.EphkRev σ.ekI) (by simp [Ephk_reveal])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem ltk_ok : RuleInv Ltk_reveal (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨by simp [eventInv_mkInstance, Ltk_reveal, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.A σ.k))) (by simp [Ltk_reveal])
  simp only [Prem.fact, stateInv_user] at hp
  obtain ⟨⟨hl, hlab, -⟩, -⟩ := hp
  refine ⟨by simp [Ltk_reveal], ?_⟩
  intro m hm
  simp only [Ltk_reveal, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.LtkRev σ.A) (by simp [Ltk_reveal])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem rules_ok (hbd : BytesDisjoint) :
    ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, generate_ok hbd⟩
  · exact ⟨_, init1_ok hbd⟩
  · exact ⟨_, (init2_ok hbd).toF⟩
  · exact ⟨_, resp1_ok hbd⟩
  · exact ⟨_, sessk_ok.toF⟩
  · exact ⟨_, ephk_ok.toF⟩
  · exact ⟨_, ltk_ok.toF⟩

/-! ## The lemmas -/

theorem key_args_Invariant {xs : List Bytes} {tr : ProofTrace} (h : (node "h" [tuple sig xs]).Invariant tr) :
    ∀ a ∈ xs, a.Invariant tr :=
  tuple_args_Invariant sig_known rfl (((node_Invariant "h" _ tr).1 h).1 _ (by simp))

/-- A component of a known session key is corrupt, with its label on the whole trace. -/
theorem comp_corrupt {trP : ProofTrace} {k : Nat} {xs : List Bytes}
    (h2 : (node "h" [tuple sig xs]).Invariant (trP.prefix k))
    (hc : ((tuple sig xs).label (trP.prefix k)).IsCorrupt trP.erase) (d : Bytes) (hd : d ∈ xs) :
    (d.label trP).IsCorrupt trP.erase := by
  have h := tuple_corrupt sig_known rfl hc d hd
  rwa [label_trP (Bytes.wellFormed_of_invariant _ _ (key_args_Invariant h2 d hd))] at h

/-- A revealed long-term key of `A`, from its label on the whole trace. -/
theorem ltk_revealed {trP : ProofTrace} {j : Nat} {l A : Bytes} (hl : l.label (trP.prefix j) = ltkLabel A)
    (hw : l.WellFormed (trP.prefix j)) (h : (l.label trP).IsCorrupt trP.erase) :
    ∃ r, ActionAt trP.erase r (LAction.user (Action.LtkRev A)) := by
  rw [← label_trP hw, hl] at h; exact h

/-- A revealed ephemeral exponent, from its label on the whole trace. -/
theorem eph_revealed {trP : ProofTrace} {j : Nat} {e : Bytes} (he : ephOk e (trP.prefix j))
    (h : (e.label trP).IsCorrupt trP.erase) : ∃ r, ActionAt trP.erase r (LAction.user (Action.EphkRev e)) := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ he.1), he.2.1] at h; exact h

/-- A long-term key of an agent whose keys are not revealed is not corrupt. -/
theorem ltk_nc {trP : ProofTrace} {j : Nat} {l A : Bytes} (h : ltkOk l A (trP.prefix j))
    (hn : ∀ i3, ActionAt trP.erase i3 (LAction.user (Action.LtkRev A)) → False) :
    ¬ (l.label trP).IsCorrupt trP.erase := fun hc => by
  obtain ⟨r, hr⟩ := ltk_revealed h.2.1 (Bytes.wellFormed_of_invariant _ _ h.1) hc
  exact hn r hr

/-- An ephemeral exponent that is not revealed is not corrupt. -/
theorem eph_nc {trP : ProofTrace} {j : Nat} {e : Bytes} (h : ephOk e (trP.prefix j))
    (hn : ∀ i3, ActionAt trP.erase i3 (LAction.user (Action.EphkRev e)) → False) :
    ¬ (e.label trP).IsCorrupt trP.erase := fun hc => by
  obtain ⟨r, hr⟩ := eph_revealed h hc
  exact hn r hr

/-- With one registration per agent, an agent has one long-term key (D62). -/
theorem reg_unique {tr : ExecTrace}
    (hreg : ∀ (A : Bytes) (i j : Nat), ActionAt tr i (LAction.user (Action.RegKey A)) ∧
      ActionAt tr j (LAction.user (Action.RegKey A)) → i = j)
    {l l' A : Bytes} (h : regOk l A tr) (h' : regOk l' A tr) : l = l' := by
  obtain ⟨j, hj, rfl⟩ := h
  obtain ⟨j', hj', rfl⟩ := h'
  rw [hreg A j j' ⟨hj, hj'⟩]

theorem reg_trP {trP : ProofTrace} {j : Nat} {l A : Bytes} (h : regOk l A (trP.prefix j).erase) :
    regOk l A trP.erase :=
  regOk_later (Trace.erase.mono _ _ (Trace.prefix_le trP j)) h

/-- The proof of `KEA_plus_KI_KCI`'s `keaplus_initiator_key`, without a reveal of the peer's key. -/
theorem init_core (hbd : BytesDisjoint) {trP : ProofTrace} (hinv : trP.Invariant)
    (hreg : ∀ (A : Bytes) (i j : Nat), ActionAt trP.erase i (LAction.user (Action.RegKey A)) ∧
      ActionAt trP.erase j (LAction.user (Action.RegKey A)) → i = j) {i1 i2 : Nat}
    {ttest I R k hkI hkR : Bytes} (hi : ActionAt trP.erase i1 (LAction.user (Action.SidI_2 ttest I R hkI hkR k)))
    (hK : ActionAt trP.erase i2 (LAction.K k : LAction Action))
    (hne : ∀ i3, ActionAt trP.erase i3 (LAction.user (Action.EphkRev ttest)) → False)
    (hns : ∀ i3, ActionAt trP.erase i3 (LAction.user (Action.SesskRev ttest)) → False)
    (hps : ∀ (i3 i4 : Nat) (tp kp : Bytes), ActionAt trP.erase i3 (LAction.user (Action.SidR_1 tp I R hkI hkR kp)) ∧
      ActionAt trP.erase i4 (LAction.user (Action.SesskRev tp)) → False)
    (hlR : ∀ i3, ActionAt trP.erase i3 (LAction.user (Action.LtkRev R)) → False) : False := by
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : accI ttest I R hkI hkR k (trP.prefix i1) :=
    Trace.eventInv_of_eventLoggedAt ri i1 trP hinv hri _ hmem
  obtain ⟨-, hkIe, he, htf, hYn, -, lkI, lkR, hIf, hRf, -, hRl, hIr, hRr, hke⟩ := hev
  have hRc := ltk_nc hRl hlR
  have htc := eph_nc he hne
  obtain ⟨hk2, hc⟩ := known_corrupt hinv hK
  rw [hke, eh] at hc hk2
  rw [hash_label] at hc
  simp only [Label.isCorrupt_join] at hc
  rcases hc with (hc | hc) | ⟨tid, i, j, hi', hj⟩
  · exact hc
  · have hy := comp_corrupt hk2 hc ((pub "g" ^ₜ lkR) ^ₜ ttest) (by simp)
    rcases dh_corrupt (x := ttest) (y := lkR) hbd (view_of_fresh hbd htf) (view_of_fresh hbd hRf) hy with h' | h'
    · exact htc h'
    · exact hRc h'
  · rcases hj with ⟨I', R', a, b, hj⟩ | ⟨I', R', a, b, hj⟩
    · -- an initiator's session: `(g^lkR)^tid = (g^lkR)^ekI`, so it is the test session
      obtain ⟨rj, hrj, hmj⟩ := hj
      have hev' : accI tid I' R' a b _ (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      obtain ⟨-, -, -, htf', -, -, lkI', lkR', -, -, -, -, -, hRr', hke'⟩ := hev'
      have hl := key_inj (by simp) hke'
      simp only [List.cons.injEq, and_true] at hl
      obtain ⟨-, h2, -, rfl⟩ := hl
      obtain rfl := reg_unique hreg (reg_trP hRr) (reg_trP hRr')
      obtain rfl := dh_right_inj hbd (view_of_fresh hbd hRf) (view_of_fresh hbd htf) (view_of_fresh hbd htf') h2
      exact hns i hi'
    · -- a responder's session: its half-keys are the test session's, so it is the partner
      obtain ⟨rj, hrj, hmj⟩ := hj
      have hev' : accR tid I' R' a b _ (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      obtain ⟨-, hb, -, htf', hXn, -, lkI', lkR', -, -, -, -, hIr', hRr', hke'⟩ := hev'
      have hl := key_inj (by simp) hke'
      simp only [List.cons.injEq, and_true] at hl
      obtain ⟨h1, h2, rfl, rfl⟩ := hl
      obtain rfl := reg_unique hreg (reg_trP hRr) (reg_trP hRr')
      obtain rfl := reg_unique hreg (reg_trP hIr) (reg_trP hIr')
      have hX := half_key hbd hXn (view_of_fresh hbd hRf) (view_of_fresh hbd htf) h2.symm
      have hY := half_key hbd hYn (view_of_fresh hbd hIf) (view_of_fresh hbd htf') h1
      rw [← hkIe] at hX
      rw [← hb] at hY
      subst hX hY
      exact hps j i tid _ ⟨⟨rj, hrj, hmj⟩, hi'⟩

/-- The proof of `KEA_plus_KI_KCI`'s `keaplus_responder_key`, without a reveal of the peer's key. -/
theorem resp_core (hbd : BytesDisjoint) {trP : ProofTrace} (hinv : trP.Invariant)
    (hreg : ∀ (A : Bytes) (i j : Nat), ActionAt trP.erase i (LAction.user (Action.RegKey A)) ∧
      ActionAt trP.erase j (LAction.user (Action.RegKey A)) → i = j) {i1 i2 : Nat}
    {ttest I R k hkI hkR : Bytes} (hi : ActionAt trP.erase i1 (LAction.user (Action.SidR_1 ttest I R hkI hkR k)))
    (hK : ActionAt trP.erase i2 (LAction.K k : LAction Action))
    (hne : ∀ i3, ActionAt trP.erase i3 (LAction.user (Action.EphkRev ttest)) → False)
    (hns : ∀ i3, ActionAt trP.erase i3 (LAction.user (Action.SesskRev ttest)) → False)
    (hps : ∀ (i3 i4 : Nat) (tp kp : Bytes), ActionAt trP.erase i3 (LAction.user (Action.SidI_2 tp I R hkI hkR kp)) ∧
      ActionAt trP.erase i4 (LAction.user (Action.SesskRev tp)) → False)
    (hlI : ∀ i3, ActionAt trP.erase i3 (LAction.user (Action.LtkRev I)) → False) : False := by
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : accR ttest I R hkI hkR k (trP.prefix i1) :=
    Trace.eventInv_of_eventLoggedAt ri i1 trP hinv hri _ hmem
  obtain ⟨-, hkRe, he, htf, hXn, -, lkI, lkR, hIf, hRf, hIl, -, hIr, hRr, hke⟩ := hev
  have hIc := ltk_nc hIl hlI
  have htc := eph_nc he hne
  obtain ⟨hk2, hc⟩ := known_corrupt hinv hK
  rw [hke, eh] at hc hk2
  rw [hash_label] at hc
  simp only [Label.isCorrupt_join] at hc
  rcases hc with (hc | hc) | ⟨tid, i, j, hi', hj⟩
  · exact hc
  · have hy := comp_corrupt hk2 hc ((pub "g" ^ₜ lkI) ^ₜ ttest) (by simp)
    rcases dh_corrupt (x := ttest) (y := lkI) hbd (view_of_fresh hbd htf) (view_of_fresh hbd hIf) hy with h' | h'
    · exact htc h'
    · exact hIc h'
  · rcases hj with ⟨I', R', a, b, hj⟩ | ⟨I', R', a, b, hj⟩
    · -- an initiator's session: its half-keys are the test session's, so it is the partner
      obtain ⟨rj, hrj, hmj⟩ := hj
      have hev' : accI tid I' R' a b _ (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      obtain ⟨-, ha, -, htf', hYn, -, lkI', lkR', -, -, -, -, hIr', hRr', hke'⟩ := hev'
      have hl := key_inj (by simp) hke'
      simp only [List.cons.injEq, and_true] at hl
      obtain ⟨h1, h2, rfl, rfl⟩ := hl
      obtain rfl := reg_unique hreg (reg_trP hIr) (reg_trP hIr')
      obtain rfl := reg_unique hreg (reg_trP hRr) (reg_trP hRr')
      have hY := half_key hbd hYn (view_of_fresh hbd hIf) (view_of_fresh hbd htf) h1.symm
      have hX := half_key hbd hXn (view_of_fresh hbd hRf) (view_of_fresh hbd htf') h2
      rw [← hkRe] at hY
      rw [← ha] at hX
      subst hX hY
      exact hps j i tid _ ⟨⟨rj, hrj, hmj⟩, hi'⟩
    · -- a responder's session: `(g^lkI)^tid = (g^lkI)^ekR`, so it is the test session
      obtain ⟨rj, hrj, hmj⟩ := hj
      have hev' : accR tid I' R' a b _ (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      obtain ⟨-, -, -, htf', -, -, lkI', lkR', -, -, -, -, hIr', -, hke'⟩ := hev'
      have hl := key_inj (by simp) hke'
      simp only [List.cons.injEq, and_true] at hl
      obtain ⟨h1, -, rfl, -⟩ := hl
      obtain rfl := reg_unique hreg (reg_trP hIr) (reg_trP hIr')
      obtain rfl := dh_right_inj hbd (view_of_fresh hbd hIf) (view_of_fresh hbd htf) (view_of_fresh hbd htf') h1
      exact hns i hi'

/-- **`keaplus_initiator_key`**, proven with Bob DyLean's methodology. Without a reveal of the
    peer's key, `init_core`. With one, there is a partner `tp` with `Y = g^tp`, and the actor's key is
    not revealed: the component `(g^tp)^lkI` is secret; a revealed session with the test's key is the
    test session or has the exponent `tp`, the partner. -/
theorem keaplus_initiator_key_proof : keaplus_initiator_key := by
  have hbd : BytesDisjoint := bytes_disjoint
  intro tr h _ _ hreg ⟨i1, i2, ttest, I, R, k, hkI, hkR, hi, hK, hne, hns, hpe, hps, hlR', hIR⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules (rules_ok hbd) tr h
  by_cases hR : ¬ ∃ i3, ActionAt trP.erase i3 (LAction.user (Action.LtkRev R))
  · exact init_core hbd hinv hreg hi hK hne hns hps fun i3 h' => hR ⟨i3, h'⟩
  obtain ⟨i3, hi3⟩ : ∃ i3, ActionAt trP.erase i3 (LAction.user (Action.LtkRev R)) := Classical.byContradiction hR
  have hlI : ∀ i5, ActionAt trP.erase i5 (LAction.user (Action.LtkRev I)) → False := fun i5 h' => hIR i5 i3 ⟨h', hi3⟩
  obtain ⟨-, i4, tp, kp, hp4⟩ := hlR' i3 hi3
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : accI ttest I R hkI hkR k (trP.prefix i1) :=
    Trace.eventInv_of_eventLoggedAt ri i1 trP hinv hri _ hmem
  obtain ⟨-, -, -, htf, -, -, lkI, lkR, hIf, hRf, hIl, -, hIr, hRr, hke⟩ := hev
  have hIc := ltk_nc hIl hlI
  obtain ⟨rp, hrp, hmp⟩ := hp4
  have hevp : accR tp I R hkI hkR kp (trP.prefix i4) := Trace.eventInv_of_eventLoggedAt rp i4 trP hinv hrp _ hmp
  obtain ⟨-, hkRe, hep, htpf, -, -, -⟩ := hevp
  have hpc := eph_nc hep fun r hr => hpe i4 r tp kp ⟨⟨rp, hrp, hmp⟩, hr⟩
  subst hkRe
  obtain ⟨hk2, hc⟩ := known_corrupt hinv hK
  rw [hke, eh] at hc hk2
  rw [hash_label] at hc
  simp only [Label.isCorrupt_join] at hc
  rcases hc with (hc | hc) | ⟨tid, i, j, hi', hj⟩
  · exact hc
  · have hy := comp_corrupt hk2 hc ((pub "g" ^ₜ tp) ^ₜ lkI) (by simp)
    rcases dh_corrupt (x := lkI) (y := tp) hbd (view_of_fresh hbd hIf) (view_of_fresh hbd htpf) hy with h' | h'
    · exact hIc h'
    · exact hpc h'
  · rcases hj with ⟨I', R', a, b, hj⟩ | ⟨I', R', a, b, hj⟩
    · -- an initiator's session: `(g^lkR)^tid = (g^lkR)^ekI`, so it is the test session
      obtain ⟨rj, hrj, hmj⟩ := hj
      have hev' : accI tid I' R' a b _ (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      obtain ⟨-, -, -, htf', -, -, lkI', lkR', -, -, -, -, -, hRr', hke'⟩ := hev'
      have hl := key_inj (by simp) hke'
      simp only [List.cons.injEq, and_true] at hl
      obtain ⟨-, h2, -, rfl⟩ := hl
      obtain rfl := reg_unique hreg (reg_trP hRr) (reg_trP hRr')
      obtain rfl := dh_right_inj hbd (view_of_fresh hbd hRf) (view_of_fresh hbd htf) (view_of_fresh hbd htf') h2
      exact hns i hi'
    · -- a responder's session: `(g^lkI)^tid = (g^tp)^lkI`, so its exponent is `tp`: the partner
      obtain ⟨rj, hrj, hmj⟩ := hj
      have hev' : accR tid I' R' a b _ (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      obtain ⟨-, -, -, htf', -, -, lkI', lkR', -, -, -, -, hIr', -, hke'⟩ := hev'
      have hl := key_inj (by simp) hke'
      simp only [List.cons.injEq, and_true] at hl
      obtain ⟨h1, -, rfl, -⟩ := hl
      obtain rfl := reg_unique hreg (reg_trP hIr) (reg_trP hIr')
      rw [dhOf_eq hbd (view_of_fresh hbd htpf) (view_of_fresh hbd hIf),
        dhOf_eq hbd (view_of_fresh hbd hIf) (view_of_fresh hbd htf')] at h1
      have hM := (node_inj h1).2
      simp only [List.cons.injEq, true_and, and_true] at hM
      rw [mkMult_comm lkI tid] at hM
      have hM' := mkMult_cancel hM
      rw [mkMult_atom (dhFactors_of_none (view_of_fresh hbd htpf)),
        mkMult_atom (dhFactors_of_none (view_of_fresh hbd htf'))] at hM'
      subst hM'
      exact hps i4 i tp kp ⟨⟨rp, hrp, hmp⟩, hi'⟩

/-- **`keaplus_responder_key`**, the same argument from the responder's side: with a reveal of the
    peer's key there is a partner `SidI_1(tp, I, R, X)` with `X = g^tp`. -/
theorem keaplus_responder_key_proof : keaplus_responder_key := by
  have hbd : BytesDisjoint := bytes_disjoint
  intro tr h _ _ hreg ⟨i1, i2, ttest, I, R, k, hkI, hkR, hi, hK, hne, hns, hpe1, _, hps, hlI', hIR⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules (rules_ok hbd) tr h
  by_cases hI : ¬ ∃ i3, ActionAt trP.erase i3 (LAction.user (Action.LtkRev I))
  · exact resp_core hbd hinv hreg hi hK hne hns hps fun i3 h' => hI ⟨i3, h'⟩
  obtain ⟨i3, hi3⟩ : ∃ i3, ActionAt trP.erase i3 (LAction.user (Action.LtkRev I)) := Classical.byContradiction hI
  have hlR : ∀ i5, ActionAt trP.erase i5 (LAction.user (Action.LtkRev R)) → False := fun i5 h' => hIR i3 i5 ⟨hi3, h'⟩
  obtain ⟨-, i4, tp, hp4⟩ := hlI' i3 hi3
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : accR ttest I R hkI hkR k (trP.prefix i1) :=
    Trace.eventInv_of_eventLoggedAt ri i1 trP hinv hri _ hmem
  obtain ⟨-, hkRe, -, htf, -, -, lkI, lkR, hIf, hRf, -, hRl, hIr, hRr, hke⟩ := hev
  have hRc := ltk_nc hRl hlR
  obtain ⟨rp, hrp, hmp⟩ := hp4
  have hevp : hkI = pub "g" ^ₜ tp ∧ ephOk tp (trP.prefix i4) ∧ isFresh tp = true :=
    Trace.eventInv_of_eventLoggedAt rp i4 trP hinv hrp _ hmp
  obtain ⟨hkIe, hep, htpf⟩ := hevp
  have hpc := eph_nc hep fun r hr => hpe1 i4 r tp hkI ⟨⟨rp, hrp, hmp⟩, hr⟩
  subst hkIe
  obtain ⟨hk2, hc⟩ := known_corrupt hinv hK
  rw [hke, eh] at hc hk2
  rw [hash_label] at hc
  simp only [Label.isCorrupt_join] at hc
  rcases hc with (hc | hc) | ⟨tid, i, j, hi', hj⟩
  · exact hc
  · have hy := comp_corrupt hk2 hc ((pub "g" ^ₜ tp) ^ₜ lkR) (by simp)
    rcases dh_corrupt (x := lkR) (y := tp) hbd (view_of_fresh hbd hRf) (view_of_fresh hbd htpf) hy with h' | h'
    · exact hRc h'
    · exact hpc h'
  · rcases hj with ⟨I', R', a, b, hj⟩ | ⟨I', R', a, b, hj⟩
    · -- an initiator's session: its exponent is `tp` and it received `g^ekR`: the partner
      obtain ⟨rj, hrj, hmj⟩ := hj
      have hev' : accI tid I' R' a b _ (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      obtain ⟨-, ha, -, htf', hYn, -, lkI', lkR', -, -, -, -, hIr', hRr', hke'⟩ := hev'
      have hl := key_inj (by simp) hke'
      simp only [List.cons.injEq, and_true] at hl
      obtain ⟨h1, h2, rfl, rfl⟩ := hl
      obtain rfl := reg_unique hreg (reg_trP hIr) (reg_trP hIr')
      obtain rfl := reg_unique hreg (reg_trP hRr) (reg_trP hRr')
      have hY := half_key hbd hYn (view_of_fresh hbd hIf) (view_of_fresh hbd htf) h1.symm
      rw [dhOf_eq hbd (view_of_fresh hbd htpf) (view_of_fresh hbd hRf),
        dhOf_eq hbd (view_of_fresh hbd hRf) (view_of_fresh hbd htf')] at h2
      have hM := (node_inj h2).2
      simp only [List.cons.injEq, true_and, and_true] at hM
      rw [mkMult_comm lkR tid] at hM
      have hM' := mkMult_cancel hM
      rw [mkMult_atom (dhFactors_of_none (view_of_fresh hbd htpf)),
        mkMult_atom (dhFactors_of_none (view_of_fresh hbd htf'))] at hM'
      subst hM'
      rw [← hkRe] at hY
      subst hY ha
      exact hps j i tp _ ⟨⟨rj, hrj, hmj⟩, hi'⟩
    · -- a responder's session: `(g^lkI)^tid = (g^lkI)^ekR`, so it is the test session
      obtain ⟨rj, hrj, hmj⟩ := hj
      have hev' : accR tid I' R' a b _ (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      obtain ⟨-, -, -, htf', -, -, lkI', lkR', -, -, -, -, hIr', -, hke'⟩ := hev'
      have hl := key_inj (by simp) hke'
      simp only [List.cons.injEq, and_true] at hl
      obtain ⟨h1, -, rfl, -⟩ := hl
      obtain rfl := reg_unique hreg (reg_trP hIr) (reg_trP hIr')
      obtain rfl := dh_right_inj hbd (view_of_fresh hbd hIf) (view_of_fresh hbd htf) (view_of_fresh hbd htf') h1
      exact hns i hi'

end KEA_plus_KCI_hwPFS
