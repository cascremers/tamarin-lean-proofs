/-
  Design document §14 item 31 (D99): `recentalive_tag` of `examples/sapic/fast/feature-xor/KCL07.spthy`,
  on Tamarin's translation of the process `new ~k; new ~id; (!Reader || !Tag)` (an RFID protocol whose
  tag answers `<id ⊕ r2, h(<r1, k>) ⊕ r2>`), with Bob DyLean's methodology and the origin lemmas; built separately, as its theory is also named `KCL07` (as `examples/features/xor/KCL07.spthy`,
  whose proof `XorKCL07Proofs` this one follows).

  The key `k` is secret; `id` and the tag's nonce `r2` are public. The reader's nonce `r1` is corrupt
  once its `Challenge(r1, 'Reader')` is logged (`chLab`, before `out(r1)`). The hash predicate says
  that `h(<r1, k>)` hashes the values of a stored tag state `State_111211111(id, k, r2, r1)` (after
  `Response(k, 'Tag')`), whose invariant records the response at `j` and that `r1`'s label was
  corrupt before `j`: the tag received `r1` (publishable) before its response. The reader's check
  `if xoredhash = id ⊕ h(<r1, k>)` is the restriction `predicate_eq` on `Pred_Eq`; its state records
  that if the check holds, a tag responded with `k` after a reader's challenge: `h(<r1, k>) =
  xoredhash ⊕ id` is publishable (counting elements modulo 2), so as `k` is secret the hash is a
  tag's, which received the reader's `r1` after its challenge. At the lemma level, `Alive(k, 'Tag')`
  is logged after that check (the origin lemmas), so the check holds.
-/
import Distribution.examples.sapic.fast.feature_xor.KCL07.Theory
import Distribution.Shared.SAPIC.FeatureTests
import TamarinDyLean.ProtocolProofs.XorNormal

open DY Tamarin Tamarin.SapicF
open Tamarin.Notation

namespace KCL07

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-- `x = <r1, k>` for a stored tag state `State_111211111(id, k, r2, r1)` (after its response). -/
def answered (x : Bytes) (tr : ExecTrace) : Prop :=
  ∃ id k r2 r1, x = ⟪r1, k⟫ ∧ Stored tr (Fact.State_111211111 id k r2 r1)

instance preds : AppPreds where
  encPred _ _ _ := False
  signPred _ _ _ := False
  commit _ := True
  hashPred x tr := answered x tr.erase

instance predsLater [Bytes.Invariants.Def] : AppPredsLater where
  encPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  signPred_later := by intro _ _ _ _ _ _ _ _ _ h; exact h
  hashPred_later := by
    intro _ _ _ _ tr1 tr2 _ hle h
    obtain ⟨id, k, r2, r1, he, hs⟩ := h
    exact ⟨id, k, r2, r1, he, hs.later (Trace.erase.mono tr1 tr2 hle)⟩

#tamarin_proof_bytes

/-! ## Labels and invariants -/

/-- The reader's nonce is corrupt once its challenge is logged. -/
def chLab (r1 : Bytes) : Label where
  IsCorrupt tr := ∃ q, ActionAt tr q (LAction.user (Action.Challenge r1 (pub "Reader")))
  isCorrupt_mono _ _ hle := fun ⟨q, hq⟩ => ⟨q, actionAt_later hle hq⟩

/-- The key: a value with the secret label. -/
def ltk (k : Bytes) (tr : ProofTrace) : Prop := k.Invariant tr ∧ k.label tr = Label.secret

theorem ltk_later {k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : ltk k tr1) : ltk k tr2 :=
  ⟨Bytes.Invariant.mono_fast k tr1 tr2 hle h.1,
    by rw [← Bytes.label.mono k tr1 tr2 hle (Bytes.wellFormed_of_invariant k tr1 h.1)]; exact h.2⟩

theorem pub_later {x : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : x.Publishable tr1) :
    x.Publishable tr2 := Bytes.Publishable.mono_fast x tr1 tr2 hle h

/-- The values every process knows: the secret key and the public identity. -/
def base (id k : Bytes) (tr : ProofTrace) : Prop := ltk k tr ∧ id.Publishable tr

theorem base_later {id k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : base id k tr1) :
    base id k tr2 := ⟨ltk_later hle h.1, pub_later hle h.2⟩

/-- The reader's nonce, with its label. -/
def rOk (r1 : Bytes) (tr : ProofTrace) : Prop := r1.Invariant tr ∧ r1.label tr = chLab r1

theorem rOk_later {r1 : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : rOk r1 tr1) : rOk r1 tr2 :=
  ⟨Bytes.Invariant.mono_fast r1 tr1 tr2 hle h.1,
    by rw [← Bytes.label.mono r1 tr1 tr2 hle (Bytes.wellFormed_of_invariant r1 tr1 h.1)]; exact h.2⟩

/-- The challenge of `r1` was logged. -/
def chal (r1 : Bytes) (tr : ExecTrace) : Prop := (chLab r1).IsCorrupt tr

/-- A tag responded with `k` after a reader's challenge. -/
def recent (k : Bytes) (tr : ExecTrace) : Prop :=
  ∃ y j l, ActionAt tr l (LAction.user (Action.Challenge y (pub "Reader"))) ∧
    ActionAt tr j (LAction.user (Action.Response k (pub "Tag"))) ∧ l < j

theorem recent_later {k : Bytes} {tr1 tr2 : ExecTrace} (hle : tr1 ≤ tr2) (h : recent k tr1) : recent k tr2 :=
  let ⟨y, j, l, hl, hj, hlj⟩ := h; ⟨y, j, l, actionAt_later hle hl, actionAt_later hle hj, hlj⟩

/-- A received nonce: it was publishable, so its label is corrupt. -/
def rcvd (r1 : Bytes) (tr : ProofTrace) : Prop := r1.Invariant tr ∧ (r1.label tr).IsCorrupt tr.erase

theorem rcvd_later {r1 : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : rcvd r1 tr1) : rcvd r1 tr2 :=
  ⟨Bytes.Invariant.mono_fast r1 tr1 tr2 hle h.1, by
    rw [← Bytes.label.mono r1 tr1 tr2 hle (Bytes.wellFormed_of_invariant r1 tr1 h.1)]
    exact (r1.label tr1).isCorrupt_mono _ _ (Trace.erase.mono _ _ hle) h.2⟩

/-- The tag responded at `j`, after it received `r1`: `r1`'s label was corrupt before `j`. -/
def responded (k r1 : Bytes) (tr : ProofTrace) : Prop :=
  r1.Invariant tr ∧ ∃ j, ActionAt tr.erase j (LAction.user (Action.Response k (pub "Tag"))) ∧
    (r1.label tr).IsCorrupt (tr.erase.prefix j)

theorem responded_later {k r1 : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : responded k r1 tr1) :
    responded k r1 tr2 := by
  obtain ⟨hi, j, hj, hc⟩ := h
  have he := Trace.erase.mono _ _ hle
  refine ⟨Bytes.Invariant.mono_fast r1 tr1 tr2 hle hi, j, actionAt_later he hj, ?_⟩
  obtain ⟨ri, hri, -⟩ := hj
  have hjl := Trace.lt_length_of_eventLoggedAt ri j _ hri
  rw [← Bytes.label.mono r1 tr1 tr2 hle (Bytes.wellFormed_of_invariant r1 tr1 hi),
    ← Trace.prefix_eq_prefix_of_le _ _ j he (by omega)]
  exact hc

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .State_1 k => ltk k tr
    | .State_11 id k | .Semistate_111 id k | .State_111 id k | .State_1111 id k | .State_1112 id k
    | .State_11111 id k | .Semistate_11121 id k | .State_11121 id k | .State_111211 id k => base id k tr
    | .State_111111 id k r1 => base id k tr ∧ rOk r1 tr
    | .State_1111111 id k r1 | .State_11111111 id k r1 => base id k tr ∧ rOk r1 tr ∧ chal r1 tr.erase
    | .State_111111111 id k r1 xh => base id k tr ∧ rOk r1 tr ∧ xh.Publishable tr
    | .State_1111111111 id k r1 xh => xh = xor(id, h(⟪r1, k⟫)) → recent k tr.erase
    | .State_1112111 id k r1 => base id k tr ∧ rcvd r1 tr
    | .State_11121111 id k r2 r1 => base id k tr ∧ r2.Publishable tr ∧ rcvd r1 tr
    | .State_111211111 id k r2 r1 => base id k tr ∧ r2.Publishable tr ∧ responded k r1 tr
    | _ => True
  inv_later := by
    intro f tr1 tr2 hle h
    have he := Trace.erase.mono _ _ hle
    cases f with
    | State_1 => exact ltk_later hle h
    | State_11 | Semistate_111 | State_111 | State_1111 | State_1112 | State_11111 | Semistate_11121
    | State_11121 | State_111211 => exact base_later hle h
    | State_111111 => exact ⟨base_later hle h.1, rOk_later hle h.2⟩
    | State_1111111 | State_11111111 =>
      exact ⟨base_later hle h.1, rOk_later hle h.2.1, (chLab _).isCorrupt_mono _ _ he h.2.2⟩
    | State_111111111 => exact ⟨base_later hle h.1, rOk_later hle h.2.1, pub_later hle h.2.2⟩
    | State_1111111111 => exact fun e => recent_later he (h e)
    | State_1112111 => exact ⟨base_later hle h.1, rcvd_later hle h.2⟩
    | State_11121111 => exact ⟨base_later hle h.1, pub_later hle h.2.1, rcvd_later hle h.2.2⟩
    | State_111211111 => exact ⟨base_later hle h.1, pub_later hle h.2.1, responded_later hle h.2.2⟩
    | _ => trivial

instance actInv : ActInv Action where
  inv _ _ _ := True

#tamarin_proof_invariant

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit

theorem hh (x : Bytes) : h(x) = node "h" [x] := app_free sig_known rfl (by decide)

/-- A value with the label `pub` is publishable. -/
theorem pub_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun _ _ c => c⟩

/-- A corrupt label flows to `pub`. -/
theorem canFlow_of_corrupt {L : Label} {tr : ExecTrace} (h : L.IsCorrupt tr) : L.CanFlow Label.pub tr :=
  fun _ hle _ => L.isCorrupt_mono _ _ hle h

/-- What a publishable hash gives. -/
theorem hash_inv {tr : ProofTrace} {x : Bytes} (h : (node "h" [x]).Publishable tr) :
    x.Publishable tr ∨ answered x tr.erase := by
  have hi := h.1
  rw [node_Invariant, shape_hash_eq] at hi
  exact hi.2 trivial

theorem ltk_not_pub {k : Bytes} {tr : ProofTrace} (hk : ltk k tr) (hp : k.Publishable tr) : False := by
  have hc := corrupt_of_canFlow hp.2
  rw [hk.2] at hc
  exact Label.not_isCorrupt_secret _ hc

theorem xor2 (a b : Bytes) : xor(a, b) = mkXor [a, b] := app_xor sig_xor [a, b]

theorem xor_pub {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    (xor(a, b)).Publishable tr :=
  app_publishable sig_known "xor" [a, b] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)

theorem pair2 (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := pair_node sig_known rfl a b

theorem tuple2_inj {a b c d : Bytes} (h : ⟪a, b⟫ = ⟪c, d⟫) : a = c ∧ b = d := by
  rw [pair2, pair2] at h
  have := (node_inj h).2
  simpa using this

/-- The reader's hash is good for counting: a hash node of a pair of fresh values. -/
theorem good_hash (hd : BytesDisjoint) {r1 k : Bytes} (hr : isFresh r1 = true) (hk : isFresh k = true) :
    XGood (h(⟪r1, k⟫)) := by
  rw [hh, pair2]
  refine .app "h" _ (by decide) (by decide) fun a ha => ?_
  simp only [List.mem_singleton] at ha
  subst ha
  refine .app "pair" _ (by decide) (by decide) fun b hb => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact .atom _ (view_none_of_fresh hd hr)
  · exact .atom _ (view_none_of_fresh hd hk)

/-- **The core of `recentalive_tag`**: if the reader's check `xoredhash = id ⊕ h(<r1, k>)` holds, a tag
    responded with `k` after the reader's challenge of `r1`. -/
theorem recent_of_check {tr : ProofTrace} (htr : tr.Invariant) {id k r1 xh : Bytes}
    (hb : base id k tr) (hr : rOk r1 tr) (hxh : xh.Publishable tr) (hidf : isFresh id = true)
    (hkf : isFresh k = true) (hr1f : isFresh r1 = true) (he : xh = xor(id, h(⟪r1, k⟫))) :
    recent k tr.erase := by
  have hd := bytes_disjoint
  have gi : XGood id := .atom _ (view_none_of_fresh hd hidf)
  have gH := good_hash hd hr1f hkf
  -- the hash is publishable: `H = (id ⊕ H) ⊕ id`
  have hH : (h(⟪r1, k⟫)).Publishable tr := by
    rw [he, xor2] at hxh
    rw [xor_cancel gi gH]
    refine mkXor_publishable ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl | rfl)
    · exact hxh
    · exact hb.2
  rw [hh] at hH
  rcases hash_inv hH with hp | ⟨id', k', r2', r1', he', u, hu⟩
  · exact (ltk_not_pub hb.1 (tuple_args_publishable sig_known rfl hp (by simp) k (by simp))).elim
  obtain ⟨rfl, rfl⟩ := tuple2_inj he'
  have hst := stored_inv htr (f := LFact.user (Fact.State_111211111 id' k r2' r1)) hu
  obtain ⟨-, -, hri, j, hj, hc⟩ := hst
  have hle := prefix_erase_le tr u
  rw [label_trP (Bytes.wellFormed_of_invariant _ _ hri), hr.2] at hc
  obtain ⟨q, hq⟩ := hc
  obtain ⟨hqj, hq'⟩ := actionAt_prefix hq
  exact ⟨r1, j, q, actionAt_later hle hq', actionAt_later hle hj, hqj⟩

/-! ## The rules keep the invariant -/

/-- A rule without outputs whose conclusions' invariants follow from its premises'. -/
theorem pass_ok (r : Rule Fact Action) (hout : ∀ σ fr, r.outs σ fr = [])
    (hconc : ∀ σ fr (tr tr' : ProofTrace), tr ≤ tr' →
      (∀ p ∈ r.prems σ fr, PersistentGlobalState.GlobalStateInv.Invariant p.fact tr) →
      ∀ c ∈ r.concs σ fr, FactInv.inv c tr') :
    RuleInv r (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  refine ⟨?_, fun tr' hle _ _ => ⟨hconc σ fr tr tr' hle hprems, by simp [hout]⟩⟩
  rw [eventInv_mkInstance]
  intro a _
  trivial⟩

set_option hygiene false in
/-- A rule whose conclusions have the invariant of its first premise (or a trivial one). -/
macro "pass " R:ident : tactic => `(tactic| (
  refine pass_ok _ (fun _ _ => rfl) ?_
  intro σ fr tr tr' hle hp c hc
  simp only [$R:ident, List.mem_cons, List.not_mem_nil, or_false] at hc
  all_goals first
    | (have h0 := prem_k hp 0 rfl
       simp only [Prem.fact, stateInv_user] at h0
       repeat' (first | (rcases hc with rfl | hc) | subst hc)
       all_goals first | trivial | exact FactInv.inv_later _ tr tr' hle h0)
    | (repeat' (first | (rcases hc with rfl | hc) | subst hc)
       all_goals trivial)))

theorem newk_ok : RuleInv newk_0_ (fun _ _ => (fun _ => Label.secret, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _
  refine ⟨by simp [eventInv_mkInstance, newk_0_, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newk_0_]⟩⟩
  intro c hc
  simp only [newk_0_, List.mem_singleton] at hc
  subst hc
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  exact ⟨hi, hl⟩⟩

theorem newid_ok : RuleInv newid_0_1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, newid_0_1, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newid_0_1]⟩⟩
  intro c hc
  simp only [newid_0_1, List.mem_singleton] at hc
  subst hc
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  exact ⟨ltk_later hle h, pub_label hi hl⟩⟩

theorem newr1_ok : RuleInv newr_0_11111 (fun _ _ => (fun r1 => chLab r1, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, newr_0_11111, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newr_0_11111]⟩⟩
  intro c hc
  simp only [newr_0_11111, List.mem_singleton] at hc
  subst hc
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  exact ⟨base_later hle h, hi, hl⟩⟩

theorem challenge_ok : RuleInv eventChallengerReader_0_111111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, eventChallengerReader_0_111111, ActInv.inv],
    fun tr' hle _ hlog => ⟨?_, by simp [eventChallengerReader_0_111111]⟩⟩
  intro c hc
  simp only [eventChallengerReader_0_111111, List.mem_singleton] at hc
  subst hc
  exact ⟨base_later hle h.1, rOk_later hle h.2, actionAt_of_logged hlog (List.mem_singleton.2 rfl)⟩⟩

theorem outr_ok : RuleInv outr_0_1111111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, outr_0_1111111, ActInv.inv], fun tr' hle _ _ => ⟨?_, ?_⟩⟩
  · intro c hc
    simp only [outr_0_1111111, List.mem_singleton] at hc
    subst hc
    exact FactInv.inv_later (Fact.State_1111111 σ.«id.1» σ.«k.1» σ.«r1.1») tr tr' hle h
  · intro m hm
    simp only [outr_0_1111111, List.mem_singleton] at hm
    subst hm
    obtain ⟨hi, hl⟩ := rOk_later hle h.2.1
    refine ⟨hi, ?_⟩
    rw [hl]
    exact canFlow_of_corrupt ((chLab _).isCorrupt_mono _ _ (Trace.erase.mono _ _ hle) h.2.2)⟩

theorem inxh_ok : RuleInv inxoredhash_0_11111111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  have h2 := prem_k hprems 1 rfl
  simp only [Prem.fact, stateInv_user, stateInv_In] at h h2
  refine ⟨by simp [eventInv_mkInstance, inxoredhash_0_11111111, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [inxoredhash_0_11111111]⟩⟩
  intro c hc
  simp only [inxoredhash_0_11111111, List.mem_singleton] at hc
  subst hc
  exact ⟨base_later hle h.1, rOk_later hle h.2.1, pub_later hle h2⟩⟩

/-- **The reader's check**: if it holds, a tag responded after a reader's challenge. -/
theorem check_ok : RuleInv ifxoredhashidhrk_0_111111111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr hwf htr _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, ifxoredhashidhrk_0_111111111, ActInv.inv],
    fun tr' hle _ _ => ⟨?_, by simp [ifxoredhashidhrk_0_111111111]⟩⟩
  intro c hc
  simp only [ifxoredhashidhrk_0_111111111, List.mem_singleton] at hc
  subst hc
  intro he
  exact recent_later (Trace.erase.mono _ _ hle)
    (recent_of_check htr h.1 h.2.1 h.2.2 hwf.1 hwf.2.1 hwf.2.2.1 he)⟩

theorem inr_ok : RuleInv inr_0_111211 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  have h2 := prem_k hprems 1 rfl
  simp only [Prem.fact, stateInv_user, stateInv_In] at h h2
  refine ⟨by simp [eventInv_mkInstance, inr_0_111211, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [inr_0_111211]⟩⟩
  intro c hc
  simp only [inr_0_111211, List.mem_singleton] at hc
  subst hc
  exact ⟨base_later hle h, rcvd_later hle ⟨h2.1, corrupt_of_canFlow h2.2⟩⟩⟩

theorem newr2_ok : RuleInv newr_0_1112111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, newr_0_1112111, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [newr_0_1112111]⟩⟩
  intro c hc
  simp only [newr_0_1112111, List.mem_singleton] at hc
  subst hc
  obtain ⟨hi, hl, -⟩ := lift3 hle (hfr 0 (by decide))
  exact ⟨base_later hle h.1, pub_label hi hl, rcvd_later hle h.2⟩⟩

/-- **The tag's response**: logged at the length of the trace before it, on which `r1` was corrupt. -/
theorem response_ok : RuleInvF eventResponsekTag_0_11121111 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ _ hprems
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  refine ⟨by simp [eventInv_mkInstance, eventResponsekTag_0_11121111, ActInv.inv],
    fun tr' hle _ hlog => ⟨?_, by simp [eventResponsekTag_0_11121111]⟩⟩
  intro c hc
  simp only [eventResponsekTag_0_11121111, List.mem_singleton] at hc
  subst hc
  obtain ⟨hb, hr2, hri, hrc⟩ := h
  refine ⟨base_later hle hb, pub_later hle hr2, Bytes.Invariant.mono_fast _ tr tr' hle hri, tr.length,
    actionAt_of_loggedAt hlog (List.mem_singleton.2 rfl), ?_⟩
  have he := Trace.erase.mono _ _ hle
  rw [← Bytes.label.mono _ tr tr' hle (Bytes.wellFormed_of_invariant _ tr hri),
    ← Trace.length_erase tr, Trace.prefix_length_of_le _ _ he]
  exact hrc⟩

/-- **The tag's answer** `<id ⊕ r2, r2 ⊕ h(<r1, k>)>`: the hash predicate holds, as its state is
    stored. -/
theorem out_ok : RuleInvP outidrrhrk_0_111211111 (fun _ _ => (fun _ => Label.pub, fun _ => Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ _ _ hlen hprems hst
  have h := prem_k hprems 0 rfl
  simp only [Prem.fact, stateInv_user] at h
  have hl1 : hs.length = 1 := by rw [hlen]; simp [outidrrhrk_0_111211111]
  match hs, hl1 with
  | [u], _ =>
  have hu := prem_k hst 0 rfl
  simp only [Prem.fact] at hu
  refine ⟨by simp [eventInv_mkInstance, outidrrhrk_0_111211111, ActInv.inv],
    fun tr' hle _ _ => ⟨by simp [outidrrhrk_0_111211111, FactInv.inv], ?_⟩⟩
  intro o ho
  simp only [outidrrhrk_0_111211111, List.mem_singleton] at ho
  subst ho
  obtain ⟨hb, hr2, hres⟩ := h
  have hb' := base_later hle hb
  have hr2' := pub_later hle hr2
  have hr1 := Bytes.Invariant.mono_fast _ tr tr' hle hres.1
  refine tuple_pub (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨xor_pub hb'.2 hr2', xor_pub hr2' ?_⟩
  rw [hh]
  refine hash_publishable (tuple_Invariant sig_known rfl (by simp) ?_) trivial ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hr1, hb'.1.1⟩
  · exact ⟨σ.«id.1», σ.«k.1», σ.«r2.1», σ.«r1.2», rfl, Stored.later (Trace.erase.mono _ _ hle) ⟨u, hu⟩⟩⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × (Bytes → Usage), RuleInvP r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, RuleInv.toP (by pass Init)⟩
  · exact ⟨_, newk_ok.toP⟩
  · exact ⟨_, newid_ok.toP⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_11)⟩
  · exact ⟨_, RuleInv.toP (by pass p_1_11)⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_111)⟩
  · exact ⟨_, RuleInv.toP (by pass Reader_0_1111)⟩
  · exact ⟨_, newr1_ok.toP⟩
  · exact ⟨_, challenge_ok.toP⟩
  · exact ⟨_, outr_ok.toP⟩
  · exact ⟨_, inxh_ok.toP⟩
  · exact ⟨_, check_ok.toP⟩
  · exact ⟨_, RuleInv.toP (by pass ifxoredhashidhrk_1_111111111)⟩
  · exact ⟨_, RuleInv.toP (by pass eventAlivekTag_0_1111111111)⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_11111111111)⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_1111111112)⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_1112)⟩
  · exact ⟨_, RuleInv.toP (by pass p_1_1112)⟩
  · exact ⟨_, RuleInv.toP (by pass Tag_0_11121)⟩
  · exact ⟨_, inr_ok.toP⟩
  · exact ⟨_, newr2_ok.toP⟩
  · exact ⟨_, response_ok.toP⟩
  · exact ⟨_, out_ok⟩
  · exact ⟨_, RuleInv.toP (by pass p_0_1112111111)⟩

/-! ## The lemma -/

#sapicf_origin_kit

attribute [local simp] Init newk_0_ newid_0_1 p_0_11 p_1_11 p_0_111 Reader_0_1111 newr_0_11111 eventChallengerReader_0_111111 outr_0_1111111 inxoredhash_0_11111111 ifxoredhashidhrk_0_111111111 ifxoredhashidhrk_1_111111111 eventAlivekTag_0_1111111111 p_0_11111111111 p_0_1111111112 p_0_1112 p_1_1112 Tag_0_11121 inr_0_111211 newr_0_1112111 eventResponsekTag_0_11121111 outidrrhrk_0_111211111 p_0_1112111111

/-- **`recentalive_tag`**: `Alive(k, 'Tag')` is logged after the reader's check
    `Pred_Eq(xoredhash, id ⊕ h(<r1, k>))`, which holds (restriction `predicate_eq`), so the check's
    state gives a tag's response after a reader's challenge, both before `Alive`. -/
theorem recentalive_tag_proof : recentalive_tag := by
  intro tr h _ hres x i hi
  obtain ⟨heq, -⟩ := hres
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantP rules rules_ok tr h
  obtain ⟨es, hes_eq, hes⟩ := build_of_reachable trace_disjoint h
  rw [hes_eq] at hi heq
  obtain ⟨pA, rA, σA, hsA, hA, rfl, haA⟩ := act_step trace_disjoint hes hi
  rule_cases mem_rules hA.mem at haA
  simp only [eventAlivekTag_0_1111111111, List.mem_singleton, Action.Alive.injEq] at haA
  obtain ⟨rfl, -⟩ := haA
  obtain ⟨u, hu1, hu, -⟩ := step_prem hA 0 rfl
  obtain ⟨pC, σC, hsC, hC, rfl, hid, hk, hr1, hxh⟩ := origin_State_1111111111 hes hu
  have he := heq _ _ _ (step_act trace_disjoint hC 0 rfl)
  have hs : σA.«xoredhash.1» = xor(σA.«id.1», h(⟪σA.«r1.1», σA.«k.1»⟫)) →
      recent σA.«k.1» (trP.prefix (pC.length + ifxoredhashidhrk_0_111111111.nFresh + 1 + 0)).erase :=
    stored_inv hinv (f := LFact.user (Fact.State_1111111111 σA.«id.1» σA.«k.1» σA.«r1.1» σA.«xoredhash.1»))
      (by rw [hes_eq]; exact build_at_st trace_disjoint hu)
  obtain ⟨y, j, l, hl, hj, hlj⟩ := hs (by rw [← hid, ← hk, ← hr1, ← hxh]; exact he)
  rw [Trace.erase_prefix] at hl hj
  obtain ⟨hlu, hl'⟩ := actionAt_prefix hl
  obtain ⟨hju, hj'⟩ := actionAt_prefix hj
  have e0 : eventAlivekTag_0_1111111111.nFresh = 0 := rfl
  exact ⟨y, j, l, ⟨⟨hl', hj'⟩, hlj⟩, by omega⟩

end KCL07
