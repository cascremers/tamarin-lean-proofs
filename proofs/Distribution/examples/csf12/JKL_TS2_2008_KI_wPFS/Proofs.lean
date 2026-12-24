/-
  Design document §16 (D58): `JKL2008_2_initiator_key` and `JKL2008_2_responder_key` of
  `examples/csf12/JKL_TS2_2008_KI_wPFS.spthy` (Jeong, Katz and Lee's TS2, key independence and weak
  perfect forward secrecy), proven with Bob DyLean's methodology.

  The rules are those of `experiments/JKL_TS2_2008-KI` (`JKLTS22008KIProofs.lean`), whose argument
  covers a revealed session with the same key: the test session or its partner. Long-term keys may
  now be revealed if a partner exists; then the components of the key are not all corrupt, as in
  `UMwPFSProofs.lean`: the partner's half-key makes the ephemeral key `g^(ekR*ekI)`, which needs an
  ephemeral reveal, which the lemmas exclude.

  Proven for this theory, not assumed (`#tamarin_disjointness`, D70): `BytesDisjoint` (design document §17, item 2).
-/
import Distribution.examples.csf12.JKL_TS2_2008_KI_wPFS.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin

open DY Tamarin
open Tamarin.Notation

namespace JKL_TS2_2008_KI_wPFS

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-! ## Labels, usages and the messages -/

/-- The label of `A`'s long-term keys: corrupt once `LtkRev(A)` is logged. -/
def ltkLabel (A : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.LtkRev A))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ltkUsage (A : Bytes) : Usage := { type := "JKLLtk", tag := "", data := some A }

/-- The label of an ephemeral exponent: corrupt once `EphkRev` of it is logged. -/
def ephLabel (e : Bytes) : Label where
  IsCorrupt tr := ∃ i, ActionAt tr i (LAction.user (Action.EphkRev e))
  isCorrupt_mono _ _ hle := fun ⟨i, h⟩ => ⟨i, actionAt_later hle h⟩

def ephUsage : Usage := { type := "JKLEph", tag := "", data := none }

/-- Corrupt once a session that derived the key `k` revealed it. -/
def revLabel (k : Bytes) : Label where
  IsCorrupt tr := ∃ tid i j I R a b, ActionAt tr i (LAction.user (Action.SesskRev tid)) ∧
    (ActionAt tr j (LAction.user (Action.SidI_2 tid I R a b k)) ∨
     ActionAt tr j (LAction.user (Action.SidR_1 tid I R a b k)))
  isCorrupt_mono _ _ hle := fun ⟨tid, i, j, I, R, a, b, hi, hj⟩ =>
    ⟨tid, i, j, I, R, a, b, actionAt_later hle hi, hj.imp (actionAt_later hle) (actionAt_later hle)⟩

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

/-- The static key `g^(lkR*lkI)`. -/
def dhOf (a b : Bytes) : Bytes := (pub "g" ^ₜ a) ^ₜ b

/-- Two long-term keys of `X` and `Y`, as the sessions use them. -/
def ltks (lX lY X Y : Bytes) (tr : ProofTrace) : Prop :=
  lX.label tr = ltkLabel X ∧ lY.label tr = ltkLabel Y ∧ isFresh lX = true ∧ isFresh lY = true ∧
    lX.WellFormed tr ∧ lY.WellFormed tr

/-- An ephemeral exponent: its label and usage. -/
def ephOk (e : Bytes) (tr : ProofTrace) : Prop :=
  e.Invariant tr ∧ e.label tr = ephLabel e ∧ e.HasUsage ephUsage tr

/-- An initiator's session `tid` derived `k = h(<I, R, g^tid, hkR, hkR^tid, g^(lkR*lkI)>)`. -/
def accI (tid I R hkI hkR k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ hkI = pub "g" ^ₜ tid ∧ ephOk tid tr ∧ ∃ lkR lkI,
    k = h(⟪I, R, hkI, hkR, hkR ^ₜ tid, dhOf lkR lkI⟫) ∧ ltks lkR lkI R I tr

/-- A responder's session `tid` derived `k = h(<I, R, X, g^tid, X^tid, g^(lkI*lkR)>)`. -/
def accR (tid I R X hkR k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ hkR = pub "g" ^ₜ tid ∧ ephOk tid tr ∧ ∃ lkI lkR,
    k = h(⟪I, R, X, hkR, X ^ₜ tid, dhOf lkI lkR⟫) ∧ ltks lkI lkR I R tr

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Ltk A l => l.Invariant tr ∧ l.label tr = ltkLabel A ∧ l.HasUsage (ltkUsage A) tr
    | .Pk A p => ∃ l, p = pub "g" ^ₜ l ∧ l.Invariant tr ∧ l.label tr = ltkLabel A ∧
        l.HasUsage (ltkUsage A) tr
    | .Init_1 e I _ l hk => (l.Invariant tr ∧ l.label tr = ltkLabel I ∧ l.HasUsage (ltkUsage I) tr) ∧
        hk = pub "g" ^ₜ e ∧ ephOk e tr
    | .Ephk e => ephOk e tr
    | .Sessk tid k => k.Invariant tr ∧ (∃ x, k = node "h" [x]) ∧ ∃ j I R a b,
        ActionAt tr.erase j (LAction.user (Action.SidI_2 tid I R a b k)) ∨
        ActionAt tr.erase j (LAction.user (Action.SidR_1 tid I R a b k))
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Ltk A l => exact lift3 hle h
    | Pk A p => obtain ⟨l, rfl, h⟩ := h; exact ⟨l, rfl, lift3 hle h⟩
    | Init_1 e I R l hk => exact ⟨lift3 hle h.1, h.2.1, lift3 hle h.2.2⟩
    | Ephk e => exact lift3 hle h
    | Sessk tid k =>
      obtain ⟨hk, hx, j, I, R, a, b, hj⟩ := h
      have he := Trace.erase.mono tr1 tr2 hle
      exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, hx, j, I, R, a, b,
        hj.imp (actionAt_later he) (actionAt_later he)⟩

instance actInv : ActInv Action where
  inv a _ tr := match a with
    | .SidI_1 tid _ _ hk => hk = pub "g" ^ₜ tid ∧ ephOk tid tr
    | .SidI_2 tid I R hkI hkR k => accI tid I R hkI hkR k tr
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

/-- `g^l` is publishable for a long-term key `l`: an atom, or itself publishable. -/
theorem gx_ltk_publishable (hbd : BytesDisjoint) {l : Bytes} {L : Label} {u : Usage} {tr : ProofTrace}
    (h : l.Invariant tr ∧ l.label tr = L ∧ l.HasUsage u tr) (hu : u ≠ Usage.nothing) :
    (pub "g" ^ₜ l).Publishable tr := by
  rcases h.2.2 with hu' | hp
  · have hlv := view_of_usage hu' hu
    rw [gx_eq hbd hlv]
    exact exp_atom_publishable (pub_publishable "g" tr) h.1 (dhFactors_of_none hlv)
  · rw [ex]; exact mkExp_publishable (dhDropAt_default (fun _ => rfl) tr) (pub_publishable "g" tr) ⟨h.1, hp⟩

theorem dhOf_Invariant {a b : Bytes} {tr : ProofTrace} (ha : a.Invariant tr) (hb : b.Invariant tr) :
    (dhOf a b).Invariant tr := by
  rw [dhOf, ex, ex]; exact mkExp_Invariant (mkExp_Invariant (pub_publishable "g" tr).1 ha) hb

/-- A corrupt static key `g^(a*b)`: one of the two keys is corrupt (counted with multiplicity). -/
theorem dh_corrupt (hbd : BytesDisjoint) {x y : Bytes} {tr : ProofTrace} {trL : ExecTrace}
    (hx : x.view? AppF = none) (hy : y.view? AppF = none) (h : ((dhOf y x).label tr).IsCorrupt trL) :
    (x.label tr).IsCorrupt trL ∨ (y.label tr).IsCorrupt trL := by
  obtain ⟨_, _, hM⟩ := mult_node_of_atoms hy hx
  rw [dhOf, gx_eq hbd hy, ex, mkExp_exp (ne_one_of_view hx) (by rw [hM]; exact node_ne_one_of (by decide))] at h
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

/-! ## The rules keep the invariant -/

theorem generate_ok (hbd : BytesDisjoint) :
    RuleInv generate_ltk (fun σ _ => (fun _ => ltkLabel σ.A, ltkUsage σ.A)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, generate_ltk], ?_⟩
  intro tr' hle _ _
  have h0 := lift3 hle (hfr 0 (by decide))
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [generate_ltk, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact h0
    · exact ⟨fr[0], rfl, h0⟩
  · intro m hm
    simp only [generate_ltk, List.mem_singleton] at hm
    subst hm
    exact gx_ltk_publishable hbd h0 ltk_ne⟩

theorem init1_ok (hbd : BytesDisjoint) : RuleInv Init_1 (fun _ _ => (fun v => ephLabel v, ephUsage)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have hp := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.I σ.lkI))) (by simp [Init_1])
  simp only [Prem.fact, stateInv_user] at hp
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Init_1, List.mem_singleton] at ha
    subst ha
    exact ⟨rfl, hfr 0 (by decide)⟩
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
    exact gx_ltk_publishable hbd he eph_ne⟩

theorem init2_ok (hbd : BytesDisjoint) : RuleInv Init_2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf _ _ _ hprems
  obtain ⟨-, hI, hR, hIf, -, -, hRf⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.user (Fact.Init_1 σ.ekI σ.I σ.R σ.lkI σ.hkI))) (by simp [Init_2])
  simp only [Prem.fact, stateInv_user] at h1
  obtain ⟨⟨hli, hll, -⟩, hhk, he⟩ := h1
  have h2 := hprems (Prem.linear (LFact.In σ.Y)) (by simp [Init_2])
  simp only [Prem.fact, stateInv_In] at h2
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.R (pub "g" ^ₜ (σ.lkR))))) (by simp [Init_2])
  simp only [Prem.fact, stateInv_user] at h3
  obtain ⟨l, hpk, hri, hrl, -⟩ := h3
  obtain rfl := gx_left hbd (view_of_fresh hbd hRf) hpk
  have hgx : σ.hkI.Publishable tr := by rw [hhk]; exact gx_ltk_publishable hbd he eph_ne
  have hx : ⟪σ.I, σ.R, σ.hkI, σ.Y, (σ.Y) ^ₜ (σ.ekI), dhOf σ.lkR σ.lkI⟫.Invariant tr :=
    tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(isPub_publishable hI tr).1, (isPub_publishable hR tr).1, hgx.1, h2.1,
        by rw [ex]; exact mkExp_Invariant h2.1 he.1, dhOf_Invariant hri hli⟩)
  have hk : h(⟪σ.I, σ.R, σ.hkI, σ.Y, (σ.Y) ^ₜ (σ.ekI), dhOf σ.lkR σ.lkI⟫).Invariant tr := by
    rw [eh]; exact hash_Invariant hx
  have hacc : accI σ.ekI σ.I σ.R σ.hkI σ.Y
      h(⟪σ.I, σ.R, σ.hkI, σ.Y, (σ.Y) ^ₜ (σ.ekI), dhOf σ.lkR σ.lkI⟫) tr :=
    ⟨hk, hhk, he, σ.lkR, σ.lkI, rfl, hrl, hll, hRf, hIf, Bytes.wellFormed_of_invariant _ _ hri,
      Bytes.wellFormed_of_invariant _ _ hli⟩
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Init_2, List.mem_singleton] at ha
    subst ha
    exact hacc
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog (a := Action.SidI_2 σ.ekI σ.I σ.R σ.hkI σ.Y
    h(⟪σ.I, σ.R, σ.hkI, σ.Y, (σ.Y) ^ₜ (σ.ekI), dhOf σ.lkR σ.lkI⟫))
    (List.mem_singleton.2 rfl)
  refine ⟨?_, by simp [Init_2]⟩
  intro c hc
  simp only [Init_2, List.mem_singleton] at hc
  subst hc
  exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, eh _⟩, j, σ.I, σ.R, _, _, .inl hj⟩⟩

theorem resp1_ok (hbd : BytesDisjoint) : RuleInv Resp_1 (fun _ _ => (fun v => ephLabel v, ephUsage)) := ⟨by
  intro σ hs fr tr hwf _ hfr _ hprems
  obtain ⟨-, hR, hRf, hI, hIf⟩ := hwf
  have h1 := hprems (Prem.linear (LFact.In σ.X)) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_In] at h1
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Ltk σ.R σ.lkR))) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_user] at h2
  obtain ⟨hri, hrl, -⟩ := h2
  have h3 := hprems (Prem.persistent (LFact.user (Fact.Pk σ.I (pub "g" ^ₜ (σ.lkI))))) (by simp [Resp_1])
  simp only [Prem.fact, stateInv_user] at h3
  obtain ⟨l, hpk, hii, hil, -⟩ := h3
  obtain rfl := gx_left hbd (view_of_fresh hbd hIf) hpk
  have he : ephOk fr[0] tr := hfr 0 (by decide)
  have hgy := gx_ltk_publishable hbd he eph_ne
  have hx : ⟪σ.I, σ.R, σ.X, pub "g" ^ₜ (fr[0]), (σ.X) ^ₜ (fr[0]),
      dhOf σ.lkI σ.lkR⟫.Invariant tr :=
    tuple_Invariant sig_known rfl (by simp) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(isPub_publishable hI tr).1, (isPub_publishable hR tr).1, h1.1, hgy.1,
        by rw [ex]; exact mkExp_Invariant h1.1 he.1, dhOf_Invariant hii hri⟩)
  have hk : h(⟪σ.I, σ.R, σ.X, pub "g" ^ₜ (fr[0]), (σ.X) ^ₜ (fr[0]),
      dhOf σ.lkI σ.lkR⟫).Invariant tr := by
    rw [eh]; exact hash_Invariant hx
  have hacc : accR fr[0] σ.I σ.R σ.X (pub "g" ^ₜ (fr[0])) h(⟪σ.I, σ.R, σ.X,
      pub "g" ^ₜ (fr[0]), (σ.X) ^ₜ (fr[0]), dhOf σ.lkI σ.lkR⟫) tr :=
    ⟨hk, rfl, he, σ.lkI, σ.lkR, rfl, hil, hrl, hIf, hRf, Bytes.wellFormed_of_invariant _ _ hii,
      Bytes.wellFormed_of_invariant _ _ hri⟩
  refine ⟨?_, ?_⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [Resp_1, List.mem_singleton] at ha
    subst ha
    exact hacc
  intro tr' hle _ hlog
  obtain ⟨j, hj⟩ := actionAt_of_logged hlog (a := Action.SidR_1 fr[0] σ.I σ.R σ.X (pub "g" ^ₜ (fr[0]))
    h(⟪σ.I, σ.R, σ.X, pub "g" ^ₜ (fr[0]), (σ.X) ^ₜ (fr[0]),
      dhOf σ.lkI σ.lkR⟫)) (List.mem_singleton.2 rfl)
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [Resp_1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact lift3 hle he
    · exact ⟨Bytes.Invariant.mono_fast _ _ _ hle hk, ⟨_, eh _⟩, j, σ.I, σ.R, _, _, .inr hj⟩
  · intro m hm
    simp only [Resp_1, List.mem_singleton] at hm
    subst hm
    exact Bytes.Publishable.mono_fast _ _ _ hle hgy⟩

theorem sessk_ok : RuleInv Sessk_reveal (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := hprems (Prem.persistent (LFact.user (Fact.Sessk σ.tid σ.k))) (by simp [Sessk_reveal])
  simp only [Prem.fact, stateInv_user] at h
  obtain ⟨hk, ⟨x, hkx⟩, j, I, R, a, b, hj⟩ := h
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
  exact ⟨σ.tid, i, j, I, R, a, b, actionAt_later hleL hi,
    hj.imp (fun h => actionAt_later hleL (actionAt_later he h)) (fun h => actionAt_later hleL (actionAt_later he h))⟩⟩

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
  obtain ⟨i, hi⟩ := actionAt_of_logged hlog (a := Action.LtkRev σ.A) (by simp [Ltk_reveal])
  intro trL hleL _
  exact ⟨i, actionAt_later hleL hi⟩⟩

theorem rules_ok (hbd : BytesDisjoint) :
    ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInv r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, generate_ok hbd⟩
  · exact ⟨_, init1_ok hbd⟩
  · exact ⟨_, init2_ok hbd⟩
  · exact ⟨_, resp1_ok hbd⟩
  · exact ⟨_, sessk_ok⟩
  · exact ⟨_, ephk_ok⟩
  · exact ⟨_, ltk_ok⟩

/-! ## The lemmas -/

theorem key_args_Invariant {xs : List Bytes} {tr : ProofTrace} (h : (node "h" [tuple sig xs]).Invariant tr) :
    ∀ a ∈ xs, a.Invariant tr :=
  tuple_args_Invariant sig_known rfl (((node_Invariant "h" _ tr).1 h).1 _ (by simp))

/-- The static key of a known session key is corrupt, on the prefix where the session was logged. -/
theorem static_corrupt {trP : ProofTrace} {i k : Nat} {xs : List Bytes} {d : Bytes} (hd : d ∈ xs)
    (h1 : (node "h" [tuple sig xs]).Invariant (trP.prefix i)) (h2 : (node "h" [tuple sig xs]).Invariant (trP.prefix k))
    (hc : ((tuple sig xs).label (trP.prefix k)).IsCorrupt trP.erase) :
    (d.label (trP.prefix i)).IsCorrupt trP.erase := by
  have hdh := tuple_corrupt sig_known rfl hc d hd
  have e1 := Bytes.label.mono _ _ _ (Trace.prefix_le trP i)
    (Bytes.wellFormed_of_invariant _ _ (key_args_Invariant h1 d hd))
  have e2 := Bytes.label.mono _ _ _ (Trace.prefix_le trP k)
    (Bytes.wellFormed_of_invariant _ _ (key_args_Invariant h2 d hd))
  rw [e2, ← e1] at hdh
  exact hdh

/-- An ephemeral exponent, when no ephemeral key is revealed: an atom. -/
theorem eph_view {trP : ProofTrace} {j : Nat} {e : Bytes}
    (hne : ∀ (i3 : Nat) (t : Bytes), ActionAt trP.erase i3 (LAction.user (Action.EphkRev t)) → False)
    (h : ephOk e (trP.prefix j)) : e.view? AppF = none := by
  rcases h.2.2 with hu | hp
  · exact view_of_usage hu eph_ne
  · rw [h.2.1] at hp
    obtain ⟨i, hi⟩ := corrupt_of_canFlow hp
    rw [Trace.erase_prefix] at hi
    exact (hne i e (actionAt_prefix hi).2).elim

theorem gx_inj (hbd : BytesDisjoint) {x x' : Bytes} (hx : x.view? AppF = none) (hx' : x'.view? AppF = none)
    (h : pub "g" ^ₜ x = pub "g" ^ₜ x') : x = x' := by
  rw [gx_eq hbd hx, gx_eq hbd hx'] at h
  have := (node_inj h).2
  simp only [List.cons.injEq, and_true, true_and] at this
  exact this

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

/-- **`JKL2008_2_initiator_key`**, proven with Bob DyLean's methodology: the initiator's key is a
    hash whose static key needs a long-term key, and whose protocol label needs a reveal by a
    session with equal components, the test session or its partner. -/
theorem JKL2008_2_initiator_key_proof : JKL2008_2_initiator_key := by
  have hbd : BytesDisjoint := bytes_disjoint
  intro tr h _ _ ⟨i1, i2, ttest, I, R, k, hkI, hkR, hi, hK, hne, hnt, hnp, hlI, hlR⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules (rules_ok hbd) tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : accI ttest I R hkI hkR k (trP.prefix i1) := Trace.eventInv_of_eventLoggedAt ri i1 trP hinv hri _ hmem
  obtain ⟨hk1, hkIe, he, lkR, lkI, hke, hRl, hIl, hRf, hIf, hRw, hIw⟩ := hev
  obtain ⟨hk2, hc⟩ := known_corrupt hinv hK
  rw [hke, eh] at hc hk1 hk2
  rw [hash_label] at hc
  simp only [Label.isCorrupt_join] at hc
  rcases hc with (hc | hc) | hc
  · exact hc
  · -- all components corrupt: a long-term reveal, hence a partner, whose half-key is `hkR`
    have hs := comp_corrupt hk2 hc (dhOf lkR lkI) (by simp)
    have hy := comp_corrupt hk2 hc (hkR ^ₜ ttest) (by simp)
    obtain ⟨i4, tp, kp, rp, hrp, hmp⟩ : ∃ i4 tp kp, ActionAt trP.erase i4
        (LAction.user (Action.SidR_1 tp I R hkI hkR kp)) := by
      rcases dh_corrupt hbd (view_of_fresh hbd hIf) (view_of_fresh hbd hRf) hs with h' | h'
      · obtain ⟨r, hr⟩ := ltk_revealed hIl hIw h'; exact hlI r hr
      · obtain ⟨r, hr⟩ := ltk_revealed hRl hRw h'; exact hlR r hr
    have hev' : accR tp I R hkI hkR kp (trP.prefix i4) := Trace.eventInv_of_eventLoggedAt rp i4 trP hinv hrp _ hmp
    obtain ⟨-, hkRe, hep, -⟩ := hev'
    rw [hkRe] at hy
    rcases dh_corrupt (x := ttest) (y := tp) hbd (eph_view hne he) (eph_view hne hep) hy with h' | h'
    · obtain ⟨r, hr⟩ := eph_revealed he h'; exact hne r ttest hr
    · obtain ⟨r, hr⟩ := eph_revealed hep h'; exact hne r tp hr
  · obtain ⟨tid, i, j, I', R', a, b, hi', hj'⟩ := hc
    rcases hj' with ⟨rj, hrj, hmj⟩ | ⟨rj, hrj, hmj⟩
    · -- an initiator with the same key: the same half-key `g^tid`, so the test session
      have hev' : accI tid I' R' a b _ (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      obtain ⟨-, hae, he', lkR', lkI', hke', -⟩ := hev'
      rw [eh] at hke'
      have h1 := (node_inj hke').2
      simp only [List.cons.injEq, and_true] at h1
      have ht := tuple_inj sig_known rfl (by simp) h1
      simp only [List.cons.injEq, and_true] at ht
      obtain ⟨-, -, hka, -⟩ := ht
      rw [hkIe, hae] at hka
      have htid := gx_inj hbd (eph_view hne he) (eph_view hne he') hka
      exact hnt i (htid ▸ hi')
    · -- a responder with the same key: the partner
      have hev' : accR tid I' R' a b _ (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      obtain ⟨-, -, -, lkI', lkR', hke', -⟩ := hev'
      rw [eh] at hke'
      have h1 := (node_inj hke').2
      simp only [List.cons.injEq, and_true] at h1
      have ht := tuple_inj sig_known rfl (by simp) h1
      simp only [List.cons.injEq, and_true] at ht
      obtain ⟨rfl, rfl, hka, hkb, -⟩ := ht
      exact hnp j i tid _ ⟨by rw [hka, hkb]; exact ⟨rj, hrj, hmj⟩, hi'⟩

/-- **`JKL2008_2_responder_key`**, the same argument from the responder's side. -/
theorem JKL2008_2_responder_key_proof : JKL2008_2_responder_key := by
  have hbd : BytesDisjoint := bytes_disjoint
  intro tr h _ _ ⟨i1, i2, ttest, I, R, k, hkI, hkR, hi, hK, hne, hnt, hnp, hlI, hlR⟩
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariant' rules (rules_ok hbd) tr h
  obtain ⟨ri, hri, hmem⟩ := hi
  have hev : accR ttest I R hkI hkR k (trP.prefix i1) := Trace.eventInv_of_eventLoggedAt ri i1 trP hinv hri _ hmem
  obtain ⟨hk1, hkRe, he, lkI, lkR, hke, hIl, hRl, hIf, hRf, hIw, hRw⟩ := hev
  obtain ⟨hk2, hc⟩ := known_corrupt hinv hK
  rw [hke, eh] at hc hk1 hk2
  rw [hash_label] at hc
  simp only [Label.isCorrupt_join] at hc
  rcases hc with (hc | hc) | hc
  · exact hc
  · -- all components corrupt: a long-term reveal, hence a partner, whose half-key is `hkI`
    have hs := comp_corrupt hk2 hc (dhOf lkI lkR) (by simp)
    have hx := comp_corrupt hk2 hc (hkI ^ₜ ttest) (by simp)
    obtain ⟨i4, tp, rp, hrp, hmp⟩ : ∃ i4 tp, ActionAt trP.erase i4 (LAction.user (Action.SidI_1 tp I R hkI)) := by
      rcases dh_corrupt hbd (view_of_fresh hbd hRf) (view_of_fresh hbd hIf) hs with h' | h'
      · obtain ⟨r, hr⟩ := ltk_revealed hRl hRw h'; exact hlR r hr
      · obtain ⟨r, hr⟩ := ltk_revealed hIl hIw h'; exact hlI r hr
    have hev' : hkI = pub "g" ^ₜ tp ∧ ephOk tp (trP.prefix i4) :=
      Trace.eventInv_of_eventLoggedAt rp i4 trP hinv hrp _ hmp
    obtain ⟨hkIe, hep⟩ := hev'
    rw [hkIe] at hx
    rcases dh_corrupt (x := ttest) (y := tp) hbd (eph_view hne he) (eph_view hne hep) hx with h' | h'
    · obtain ⟨r, hr⟩ := eph_revealed he h'; exact hne r ttest hr
    · obtain ⟨r, hr⟩ := eph_revealed hep h'; exact hne r tp hr
  · obtain ⟨tid, i, j, I', R', a, b, hi', hj'⟩ := hc
    rcases hj' with ⟨rj, hrj, hmj⟩ | ⟨rj, hrj, hmj⟩
    · -- an initiator with the same key: the partner
      have hev' : accI tid I' R' a b _ (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      obtain ⟨-, -, -, lkR', lkI', hke', -⟩ := hev'
      rw [eh] at hke'
      have h1 := (node_inj hke').2
      simp only [List.cons.injEq, and_true] at h1
      have ht := tuple_inj sig_known rfl (by simp) h1
      simp only [List.cons.injEq, and_true] at ht
      obtain ⟨rfl, rfl, hka, hkb, -⟩ := ht
      exact hnp j i tid _ ⟨by rw [hka, hkb]; exact ⟨rj, hrj, hmj⟩, hi'⟩
    · -- a responder with the same key: the same half-key `g^tid`, so the test session
      have hev' : accR tid I' R' a b _ (trP.prefix j) := Trace.eventInv_of_eventLoggedAt rj j trP hinv hrj _ hmj
      obtain ⟨-, hbe, he', lkI', lkR', hke', -⟩ := hev'
      rw [eh] at hke'
      have h1 := (node_inj hke').2
      simp only [List.cons.injEq, and_true] at h1
      have ht := tuple_inj sig_known rfl (by simp) h1
      simp only [List.cons.injEq, and_true] at ht
      obtain ⟨-, -, -, hkb, -⟩ := ht
      rw [hkRe, hbe] at hkb
      have htid := gx_inj hbd (eph_view hne he) (eph_view hne he') hkb
      exact hnt i (htid ▸ hi')

end JKL_TS2_2008_KI_wPFS
