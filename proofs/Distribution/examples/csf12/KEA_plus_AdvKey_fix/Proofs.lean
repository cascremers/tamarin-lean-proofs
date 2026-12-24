/-
  Design document §16 (D59, D60): `keaplus_initiator_key` and `keaplus_responder_key` of
  `examples/csf12/KEA_plus_AdvKey-fix.spthy` (KEA+ with adversarial key registration, fixed by
  putting both public keys in the key derivation), proven with Bob DyLean's methodology.

  The labels: a long-term key `lk` is corrupt once `LtkRev(g^lk)` is logged, an ephemeral exponent
  once `EphkRev` of it is; the hash of a session key also once a session that derived it revealed
  it. A public key is honest (`g^lk`) or registered by the adversary, which logs `LtkRev` of it.
  The initiator's key `h(<Y^lkI, pkR^ekI, I, R, pkI, pkR>)` is a hash of a tuple, corrupt only if
  every component is; `pkR^ekI` needs `lkR` or `ekI`. A session that derived the same key and
  revealed it is the test session, or its partner: the key's components fix the other half-keys,
  by the normal forms of received half-keys (`exp_half_key`, D59), which needs the sessions'
  exponents to be atoms; the fresh values of a rule are (D60).

  Proven for this theory, not assumed (`#tamarin_disjointness`, D70): `BytesDisjoint` (design document §17, item 2).
-/
import Distribution.examples.csf12.KEA_plus_AdvKey_fix.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.ProtocolProofs.DHNormal

open DY Tamarin
open Tamarin.Notation

namespace KEA_plus_AdvKey_fix

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and the messages -/

/-- The label of the long-term key of the public key `p`: corrupt once `LtkRev(p)` is logged. -/
def ltkLabel (p : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.LtkRev p))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ltkUsage : Usage := { type := "KEALtk", tag := "", data := none }

/-- The label of an ephemeral exponent: corrupt once `EphkRev` of it is logged. -/
def ephLabel (e : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.EphkRev e))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ephUsage : Usage := { type := "KEAEph", tag := "", data := none }

/-- The session `tid` derived the key `k`, at `j`. -/
def derived (tr : ExecTrace) (j : Nat) (tid k : Bytes) : Prop :=
  (∃ I R a b c d, ActionAt tr j (LAction.user (Action.SidI_2 tid I R a b k c d))) ∨
    ∃ I R a b c d, ActionAt tr j (LAction.user (Action.SidR_1 tid I R a b k c d))

theorem derived_later {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) {j : Nat} {tid k : Bytes}
    (h : derived tr1 j tid k) : derived tr2 j tid k := by
  rcases h with ⟨I, R, a, b, c, d, h⟩ | ⟨I, R, a, b, c, d, h⟩
  · exact .inl ⟨I, R, a, b, c, d, actionAt_later hle h⟩
  · exact .inr ⟨I, R, a, b, c, d, actionAt_later hle h⟩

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

/-- A long-term key: its label (by its public key) and usage. -/
def ltkOk (l : Bytes) (tr : ProofTrace) : Prop :=
  l.Invariant tr ∧ l.label tr = ltkLabel (pub "g" ^ₜ l) ∧ l.HasUsage ltkUsage tr

/-- An ephemeral exponent: its label and usage. -/
def ephOk (e : Bytes) (tr : ProofTrace) : Prop :=
  e.Invariant tr ∧ e.label tr = ephLabel e ∧ e.HasUsage ephUsage tr

/-- A public key: honest, `g^l` for a fresh long-term key `l`; or registered by the adversary,
    which logged `LtkRev` of it. -/
def pkOk (p : Bytes) (tr : ProofTrace) : Prop :=
  (∃ l, p = pub "g" ^ₜ l ∧ l.label tr = ltkLabel p ∧ l.WellFormed tr ∧ isFresh l = true) ∨
    ∃ j, ActionAt tr.erase j (LAction.user (Action.LtkRev p))

/-- An initiator's session `tid` derived `k = h(<Y^lkI, pkR^tid, I, R, g^lkI, pkR>)`. -/
def accI (tid I R hkI Y k pkI pkR : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ hkI = pub "g" ^ₜ tid ∧ ephOk tid tr ∧ isFresh tid = true ∧ IsNormal sig Y ∧
    (∃ lkI, isFresh lkI = true ∧ pkI = pub "g" ^ₜ lkI ∧ lkI.label tr = ltkLabel pkI ∧
      lkI.WellFormed tr ∧
      k = h(⟪Y ^ₜ lkI, pkR ^ₜ tid, I, R, pkI, pkR⟫)) ∧
    pkOk pkR tr

/-- A responder's session `tid` derived `k = h(<pkI^tid, X^lkR, I, R, pkI, g^lkR>)`. -/
def accR (tid I R X hkR k pkI pkR : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ hkR = pub "g" ^ₜ tid ∧ ephOk tid tr ∧ isFresh tid = true ∧ IsNormal sig X ∧
    (∃ lkR, isFresh lkR = true ∧ pkR = pub "g" ^ₜ lkR ∧ lkR.label tr = ltkLabel pkR ∧
      lkR.WellFormed tr ∧
      k = h(⟪pkI ^ₜ tid, X ^ₜ lkR, I, R, pkI, pkR⟫)) ∧
    pkOk pkI tr

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk _ l => ltkOk l tr
    | .Pk _ p => (∃ l, p = pub "g" ^ₜ l ∧ ltkOk l tr ∧ isFresh l = true) ∨
        (p.Publishable tr ∧ ∃ j, ActionAt tr.erase j (LAction.user (Action.LtkRev p)))
    | .Init_1 e _ _ l hk => ltkOk l tr ∧ hk = pub "g" ^ₜ e ∧ ephOk e tr
    | .Ephk e => ephOk e tr
    | .Sessk tid k => k.Invariant tr ∧ (∃ x, k = node "h" [x]) ∧ ∃ j, derived tr.erase j tid k
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono tr1 tr2 hle
    cases f with
    | Ltk A l => exact lift3 hle h
    | Pk A p =>
      rcases h with ⟨l, rfl, hl, hf⟩ | ⟨hp, j, hj⟩
      · exact .inl ⟨l, rfl, lift3 hle hl, hf⟩
      · exact .inr ⟨Bytes.Publishable.mono_fast _ _ _ hle hp, j, actionAt_later he hj⟩
    | Init_1 e I R l hk => exact ⟨lift3 hle h.1, h.2.1, lift3 hle h.2.2⟩
    | Ephk e => exact lift3 hle h
    | Sessk tid k =>
      obtain ⟨hk, hx, j, hj⟩ := h
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, hx, j, derived_later he hj⟩

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .SidI_2 tid I R hkI Y k pkI pkR => accI tid I R hkI Y k pkI pkR tr
    | .SidR_1 tid I R X hkR k pkI pkR => accR tid I R X hkR k pkI pkR tr
    | _ => True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit
/-! ## Messages and Diffie-Hellman values -/

theorem eh (xs : List Bytes) : app sig "h" xs = node "h" xs := app_reserved sig_known rfl (by decide) (by decide)
theorem ex (x e : Bytes) : x ^ₜ e = mkExp x e := app_exp rfl x e

theorem ltk_ne : ltkUsage ≠ Usage.nothing := by simp [ltkUsage, Usage.nothing]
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

/-- The invariant of a public key gives its `pkOk` and its invariant. -/
theorem pk_ok (hbd : BytesDisjoint) {A p : Bytes} {tr : ProofTrace} (h : FactInv.inv (Fact.Pk A p) tr) :
    pkOk p tr ∧ p.Invariant tr := by
  rcases h with ⟨l, rfl, hl, hf⟩ | ⟨hp, j, hj⟩
  · exact ⟨.inl ⟨l, rfl, hl.2.1, Bytes.wellFormed_of_invariant _ _ hl.1, hf⟩, (gx_publishable hbd hl ltk_ne).1⟩
  · exact ⟨.inr ⟨j, hj⟩, hp.1⟩

/-! ## The rules keep the invariant -/

theorem generate_ok (hbd : BytesDisjoint) :
    RuleInvF generate_ltk (fun _ _ => (fun v => ltkLabel (pub "g" ^ₜ v), ltkUsage)) := ⟨by
  intro σ hs fr tr _ _ hfr hfresh _ _
  refine ⟨by simp [eventInv_mkInstance, generate_ltk], ?_⟩
  intro tr' hle _ _
  have h0 : ltkOk fr[0] tr' := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [generate_ltk, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h0
    · exact .inl ⟨fr[0], rfl, h0, (hfresh 0 (by decide)).1⟩
  · intro m hm
    simp only [generate_ltk, List.mem_singleton] at hm
    subst hm
    exact gx_publishable hbd h0 ltk_ne⟩

theorem genadv_ok : RuleInv generate_ltk_adv (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h1 := hprems (Prem.linear (LFact.In ⟪σ.A, σ.pk⟫)) (by simp [generate_ltk_adv])
  simp only [Prem.fact, stateInv_In] at h1
  have hp : σ.pk.Publishable tr := tuple_args_publishable sig_known rfl h1 (by simp) σ.pk (by simp)
  refine ⟨by simp [eventInv_mkInstance, generate_ltk_adv, ActInv.inv], ?_⟩
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog (a := Action.LtkRev σ.pk) (by simp [generate_ltk_adv])
  refine ⟨?_, by simp [generate_ltk_adv]⟩
  intro c hc
  simp only [generate_ltk_adv, List.mem_singleton] at hc
  subst hc
  exact .inr ⟨Bytes.Publishable.mono_fast _ _ _ hle hp, j, hj⟩⟩

theorem init1_ok (hbd : BytesDisjoint) : RuleInv Init_1 (fun _ _ => (fun v => ephLabel v, ephUsage)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.I σ.lkI))) (by simp [Init_1])
  simp only [Prem.fact, stateInv_user] at hp
  refine ⟨by simp [eventInv_mkInstance, Init_1, ActInv.inv], ?_⟩
  intro tr' hle _ _
  have he : ephOk fr[0] tr' := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Init_1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨lift3 hle hp, rfl, he⟩
    · exact he
  · intro m hm
    simp only [Init_1, List.mem_singleton] at hm
    subst hm
    exact gx_publishable hbd he eph_ne⟩

theorem init2_ok (hbd : BytesDisjoint) : RuleInv Init_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  obtain ⟨hef, hI, hR, hIf, -, hYn, -⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.user (Fact.Init_1 σ.ekI σ.I σ.R σ.lkI σ.hkI))) (by simp [Init_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨hl, hhk, he⟩ := h1
  have h2 := hprems (Prem.linear (LFact.In σ.Y)) (by simp [Init_2])
  simp only [Prem.fact, stateInv_In] at h2
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.R σ.pkR))) (by simp [Init_2])
  simp only [Prem.fact, stateInv_user] at h3
  obtain ⟨hpk, hpi⟩ := pk_ok hbd h3
  have hx : ⟪(σ.Y) ^ₜ (σ.lkI), (σ.pkR) ^ₜ (σ.ekI), σ.I, σ.R,
      pub "g" ^ₜ (σ.lkI), σ.pkR⟫.Invariant tr :=
    tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨dhOf_Invariant h2.1 hl.1, dhOf_Invariant hpi he.1, (isPub_publishable hI tr).1,
        (isPub_publishable hR tr).1, (gx_publishable hbd hl ltk_ne).1, hpi⟩)
  have hk : h(⟪(σ.Y) ^ₜ (σ.lkI), (σ.pkR) ^ₜ (σ.ekI), σ.I, σ.R,
      pub "g" ^ₜ (σ.lkI), σ.pkR⟫).Invariant tr := by
    rw [eh]; exact hash_Invariant hx
  have hacc : accI σ.ekI σ.I σ.R σ.hkI σ.Y h(⟪(σ.Y) ^ₜ (σ.lkI),
      (σ.pkR) ^ₜ (σ.ekI), σ.I, σ.R, pub "g" ^ₜ (σ.lkI), σ.pkR⟫)
      (pub "g" ^ₜ (σ.lkI)) σ.pkR tr :=
    ⟨hk, hhk, he, hef, hYn, ⟨σ.lkI, hIf, rfl, hl.2.1, Bytes.wellFormed_of_invariant _ _ hl.1, rfl⟩, hpk⟩
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Init_2, List.mem_singleton] at ha
    subst ha
    exact hacc
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog (a := Action.SidI_2 σ.ekI σ.I σ.R σ.hkI σ.Y
    h(⟪(σ.Y) ^ₜ (σ.lkI), (σ.pkR) ^ₜ (σ.ekI), σ.I, σ.R,
      pub "g" ^ₜ (σ.lkI), σ.pkR⟫) (pub "g" ^ₜ (σ.lkI)) σ.pkR)
    (List.mem_singleton.2 rfl)
  refine ⟨?_, by simp [Init_2]⟩
  intro c hc
  simp only [Init_2, List.mem_singleton] at hc
  subst hc
  exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, eh _⟩, j, .inl ⟨_, _, _, _, _, _, hj⟩⟩⟩

theorem resp1_ok (hbd : BytesDisjoint) : RuleInvF Resp_1 (fun _ _ => (fun v => ephLabel v, ephUsage)) := ⟨by
  intro σ hs fr tr hwf _ hfr hfresh _ hprems
  obtain ⟨hXn, hR, hRf, hI, -⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.In σ.X)) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_In] at h1
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.R σ.lkR))) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_user] at h2
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.I σ.pkI))) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_user] at h3
  obtain ⟨hpk, hpi⟩ := pk_ok hbd h3
  have he : ephOk fr[0] tr := hfr 0 (by decide)
  have hgy := gx_publishable hbd he eph_ne
  have hx : ⟪(σ.pkI) ^ₜ (fr[0]), (σ.X) ^ₜ (σ.lkR), σ.I, σ.R, σ.pkI,
      pub "g" ^ₜ (σ.lkR)⟫.Invariant tr :=
    tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨dhOf_Invariant hpi he.1, dhOf_Invariant h1.1 h2.1, (isPub_publishable hI tr).1,
        (isPub_publishable hR tr).1, hpi, (gx_publishable hbd h2 ltk_ne).1⟩)
  have hk : h(⟪(σ.pkI) ^ₜ (fr[0]), (σ.X) ^ₜ (σ.lkR), σ.I, σ.R, σ.pkI,
      pub "g" ^ₜ (σ.lkR)⟫).Invariant tr := by
    rw [eh]; exact hash_Invariant hx
  have hacc : accR fr[0] σ.I σ.R σ.X (pub "g" ^ₜ (fr[0])) h(tuple sig
      [(σ.pkI) ^ₜ (fr[0]), (σ.X) ^ₜ (σ.lkR), σ.I, σ.R, σ.pkI, pub "g" ^ₜ (σ.lkR)])
      σ.pkI (pub "g" ^ₜ (σ.lkR)) tr :=
    ⟨hk, rfl, he, (hfresh 0 (by decide)).1, hXn,
      ⟨σ.lkR, hRf, rfl, h2.2.1, Bytes.wellFormed_of_invariant _ _ h2.1, rfl⟩, hpk⟩
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Resp_1, List.mem_singleton] at ha
    subst ha
    exact hacc
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionAt_of_logged ⟨_, hlog⟩ (a := Action.SidR_1 fr[0] σ.I σ.R σ.X (pub "g" ^ₜ (fr[0]))
    h(⟪(σ.pkI) ^ₜ (fr[0]), (σ.X) ^ₜ (σ.lkR), σ.I, σ.R, σ.pkI,
      pub "g" ^ₜ (σ.lkR)⟫) σ.pkI (pub "g" ^ₜ (σ.lkR))) (List.mem_singleton.2 rfl)
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Resp_1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact lift3 hle he
    · exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, eh _⟩, j, .inr ⟨_, _, _, _, _, _, hj⟩⟩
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
  obtain ⟨hl, hlab, -⟩ := hp
  refine ⟨by simp [Ltk_reveal], ?_⟩
  intro m hm
  simp only [Ltk_reveal, List.mem_singleton] at hm
  subst hm
  have hwf := Bytes.wellFormed_of_invariant _ tr hl
  refine ⟨Bytes.Invariant.mono_fast _ tr tr' hle hl, ?_⟩
  rw [← Bytes.label.mono _ tr tr' hle hwf, hlab]
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.LtkRev (pub "g" ^ₜ (σ.k))) (by simp [Ltk_reveal])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem rules_ok (hbd : BytesDisjoint) :
    ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, generate_ok hbd⟩
  · exact ⟨_, genadv_ok.toF⟩
  · exact ⟨_, (init1_ok hbd).toF⟩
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

/-- A revealed long-term key of the public key `p`, from its label on the whole trace. -/
theorem ltk_revealed {trP : ProofTrace} {j : Nat} {l p : Bytes} (hl : l.label (trP.prefix j) = ltkLabel p)
    (hw : l.WellFormed (trP.prefix j)) (h : (l.label trP).IsCorrupt trP.erase) :
    ∃ r, ActionAt trP.erase r (LAction.user (Action.LtkRev p)) := by
  rw [← label_trP hw, hl] at h; exact h

/-- A revealed ephemeral exponent, from its label on the whole trace. -/
theorem eph_revealed {trP : ProofTrace} {j : Nat} {e : Bytes} (he : ephOk e (trP.prefix j))
    (h : (e.label trP).IsCorrupt trP.erase) : ∃ r, ActionAt trP.erase r (LAction.user (Action.EphkRev e)) := by
  rw [← label_trP (Bytes.wellFormed_of_invariant _ _ he.1), he.2.1] at h; exact h

/-- An honest public key, unless `LtkRev` of it is logged. -/
theorem pk_honest {trP : ProofTrace} {j : Nat} {p : Bytes} (h : pkOk p (trP.prefix j))
    (hn : ∀ i3, ActionAt trP.erase i3 (LAction.user (Action.LtkRev p)) → False) :
    ∃ l, p = pub "g" ^ₜ l ∧ l.label (trP.prefix j) = ltkLabel p ∧ l.WellFormed (trP.prefix j) ∧
      isFresh l = true := by
  rcases h with h | ⟨r, hr⟩
  · exact h
  · exact (hn r (actionAt_later (Trace.erase.mono _ _ (Trace.prefix_le trP j)) hr)).elim

/-- **`keaplus_initiator_key`**, proven with Bob DyLean's methodology: the component `pkR^ekI` of
    the key would be corrupt, which needs a revealed long-term or ephemeral key; or a session that
    derived the same key revealed it, which is the test session or, by the key's components, its
    partner. -/
theorem keaplus_initiator_key_proof : keaplus_initiator_key := by
  have hbd : BytesDisjoint := bytes_disjoint
  intro tr h _ _ ⟨i1, i2, ttest, I, R, k, hkI, hkR, kI, kR, hi, hK, hne, hns, _, hps, _, hlR⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules (rules_ok hbd) tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : accI ttest I R hkI hkR k kI kR (trP.prefix i1) :=
    Trace.eventInv_of_eventLoggedAt ri i1 trP hinv hri _ hmem
  obtain ⟨-, hkIe, he, htf, hYn, ⟨lkI, hIf, rfl, -, -, hke⟩, hpk⟩ := hev
  obtain ⟨lkR, rfl, hRl, hRw, hRf⟩ := pk_honest hpk hlR
  obtain ⟨hk2, hc⟩ := known_corrupt hinv hK
  rw [hke, eh] at hc hk2
  rw [hash_label] at hc
  simp only [Label.isCorrupt_join] at hc
  rcases hc with (hc | hc) | ⟨tid, i, j, hi', hj⟩
  · exact hc
  · have hy := comp_corrupt hk2 hc ((pub "g" ^ₜ lkR) ^ₜ ttest) (by simp)
    rcases dh_corrupt (x := ttest) (y := lkR) hbd (view_of_fresh hbd htf) (view_of_fresh hbd hRf) hy with h' | h'
    · obtain ⟨r, hr⟩ := eph_revealed he h'; exact hne r hr
    · obtain ⟨r, hr⟩ := ltk_revealed hRl hRw h'; exact hlR r hr
  · rcases hj with ⟨I', R', a, b, c, d, hj⟩ | ⟨I', R', a, b, c, d, hj⟩
    · -- an initiator's session: `pkR^tid = pkR^ekI`, so it is the test session
      obtain ⟨rj, hrj, hmj⟩ := hj
      have hev' : accI tid I' R' a b _ c d (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      obtain ⟨-, -, -, htf', -, ⟨lkI', -, rfl, -, -, hke'⟩, -⟩ := hev'
      have hl := key_inj (by simp) hke'
      simp only [List.cons.injEq, and_true] at hl
      obtain ⟨-, h2, -, -, -, rfl⟩ := hl
      obtain rfl := dh_right_inj hbd (view_of_fresh hbd hRf) (view_of_fresh hbd htf) (view_of_fresh hbd htf') h2
      exact hns i hi'
    · -- a responder's session: its half-keys are the test session's, so it is the partner
      obtain ⟨rj, hrj, hmj⟩ := hj
      have hev' : accR tid I' R' a b _ c d (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      obtain ⟨-, hb, -, htf', hXn, ⟨lkR', hRf', rfl, -, -, hke'⟩, -⟩ := hev'
      have hl := key_inj (by simp) hke'
      simp only [List.cons.injEq, and_true] at hl
      obtain ⟨h1, h2, rfl, rfl, rfl, h6⟩ := hl
      obtain rfl := gx_inj hbd (view_of_fresh hbd hRf) (view_of_fresh hbd hRf') h6
      have hY := half_key hbd hYn (view_of_fresh hbd hIf) (view_of_fresh hbd htf') h1
      have hX := half_key hbd hXn (view_of_fresh hbd hRf) (view_of_fresh hbd htf) h2.symm
      rw [← hkIe] at hX
      rw [← hb] at hY
      subst hX hY
      exact hps j i tid _ _ _ ⟨⟨rj, hrj, hmj⟩, hi'⟩

/-- **`keaplus_responder_key`**, the same argument from the responder's side. -/
theorem keaplus_responder_key_proof : keaplus_responder_key := by
  have hbd : BytesDisjoint := bytes_disjoint
  intro tr h _ _ ⟨i1, i2, ttest, I, R, k, hkI, hkR, kI, kR, hi, hK, hne, hns, _, _, hps, _, hlI⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules (rules_ok hbd) tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : accR ttest I R hkI hkR k kI kR (trP.prefix i1) :=
    Trace.eventInv_of_eventLoggedAt ri i1 trP hinv hri _ hmem
  obtain ⟨-, hkRe, he, htf, hXn, ⟨lkR, hRf, rfl, -, -, hke⟩, hpk⟩ := hev
  obtain ⟨lkI, rfl, hIl, hIw, hIf⟩ := pk_honest hpk hlI
  obtain ⟨hk2, hc⟩ := known_corrupt hinv hK
  rw [hke, eh] at hc hk2
  rw [hash_label] at hc
  simp only [Label.isCorrupt_join] at hc
  rcases hc with (hc | hc) | ⟨tid, i, j, hi', hj⟩
  · exact hc
  · have hy := comp_corrupt hk2 hc ((pub "g" ^ₜ lkI) ^ₜ ttest) (by simp)
    rcases dh_corrupt (x := ttest) (y := lkI) hbd (view_of_fresh hbd htf) (view_of_fresh hbd hIf) hy with h' | h'
    · obtain ⟨r, hr⟩ := eph_revealed he h'; exact hne r hr
    · obtain ⟨r, hr⟩ := ltk_revealed hIl hIw h'; exact hlI r hr
  · rcases hj with ⟨I', R', a, b, c, d, hj⟩ | ⟨I', R', a, b, c, d, hj⟩
    · -- an initiator's session: its half-keys are the test session's, so it is the partner
      obtain ⟨rj, hrj, hmj⟩ := hj
      have hev' : accI tid I' R' a b _ c d (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      obtain ⟨-, ha, -, htf', hYn, ⟨lkI', hIf', rfl, -, -, hke'⟩, -⟩ := hev'
      have hl := key_inj (by simp) hke'
      simp only [List.cons.injEq, and_true] at hl
      obtain ⟨h1, h2, rfl, rfl, h5, rfl⟩ := hl
      obtain rfl := gx_inj hbd (view_of_fresh hbd hIf) (view_of_fresh hbd hIf') h5
      have hY := half_key hbd hYn (view_of_fresh hbd hIf) (view_of_fresh hbd htf) h1.symm
      have hX := half_key hbd hXn (view_of_fresh hbd hRf) (view_of_fresh hbd htf') h2
      rw [← hkRe] at hY
      rw [← ha] at hX
      subst hX hY
      exact hps j i tid _ _ _ ⟨⟨rj, hrj, hmj⟩, hi'⟩
    · -- a responder's session: `pkI^tid = pkI^ekR`, so it is the test session
      obtain ⟨rj, hrj, hmj⟩ := hj
      have hev' : accR tid I' R' a b _ c d (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      obtain ⟨-, -, -, htf', -, ⟨lkR', -, rfl, -, -, hke'⟩, -⟩ := hev'
      have hl := key_inj (by simp) hke'
      simp only [List.cons.injEq, and_true] at hl
      obtain ⟨h1, -, -, -, rfl, -⟩ := hl
      obtain rfl := dh_right_inj hbd (view_of_fresh hbd hIf) (view_of_fresh hbd htf) (view_of_fresh hbd htf') h1
      exact hns i hi'

end KEA_plus_AdvKey_fix
