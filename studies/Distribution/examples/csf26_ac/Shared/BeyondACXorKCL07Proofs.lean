/-
  Beyond Tamarin (improvement item 20, D267): `recentalive_tag` of `examples/csf26-ac/fast/KCL07.spthy`
  (and of `examples/csf26-ac/jcs19-xor-UD/KCL07.spthy`, the same text), the copy of `KCL07` whose
  exclusive or is the user-defined AC symbol `xorr` with unit `zeroo`, on which Tamarin times out
  within the corpus's limits (`results/replay.tsv` status `tamarin-timeout`; it verifies the lemma of
  the builtin original). The proof of `Distribution/examples/csf18_xor/KCL07/Proofs.lean` ported as
  `ACXorCRxorFastProofs` was (`KnownEqsAC` and the `_ac` proof setup, `mkXorU`, `xor_cancelU`,
  `mkAC_publishable`; design document §14 item 38, D204–D206). Without hypotheses (D70); listed in
  the historical `beyond.tsv` inventory. The original's description follows.
-/
/-
  Design document §16: the lemma `recentalive_tag` of `examples/features/xor/KCL07.spthy`, an RFID
  protocol whose tag answers `<id ⊕ r2, h(<r1, k>) ⊕ r2>`, proven with Bob DyLean's methodology,
  without hypotheses.

  A sum is a generic node (the meet of its elements' labels), so the tag's answer is publishable
  only if `id` is: here `id` is public and only the key `k` is secret. The hash predicate says that
  `h(<r1, k>)` comes from a tag step with `Response(k, 'Tag')` at `j` that received `r1`: a fresh
  `r1` was generated before `j`. The reader accepts `xoredhash = id ⊕ h(<r1, k>)` (a restriction),
  so `h(<r1, k>) = xoredhash ⊕ id` is publishable (counting elements modulo 2,
  `TamarinDyLean/ProtocolProofs/XorNormal.lean`); since `k` is secret, the hash is a tag's, and its challenge is the
  reader's, logged before the tag's response.
-/
import Distribution.examples.csf26_ac.Shared.BeyondACXorKCL07
import TamarinDyLean.ProtocolProofs.ACXorNormal
import TamarinDyLean.ProtocolProofs.ACProofSetup
import TamarinDyLean.ProtocolProofs.ProofSetup
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.XorNormal

open DY Tamarin
open Tamarin.Notation

namespace KCL07

#tamarin_proof_traces

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

/-- `x = <r1, k>` for a tag step at `j` with `Response(k, 'Tag')` that received `r1`: a fresh `r1`
    was generated before `j`. -/
def answered (x : Bytes) (tr : ExecTrace) : Prop :=
  ∃ j r1 k, x = ⟪r1, k⟫ ∧ ActionAt tr j (LAction.user (Action.Response k (pub "Tag"))) ∧
    ∀ p, r1 = freshAt p → p < j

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
    obtain ⟨j, r1, k, h1, h2, h3⟩ := h
    exact ⟨j, r1, k, h1, actionAt_later (Trace.erase.mono tr1 tr2 hle) h2, h3⟩

#tamarin_proof_bytes

/-! ## Invariants of facts and actions -/

/-- The key of `Setup`: a fresh value with the secret label. -/
def ltk (k : Bytes) (tr : ProofTrace) : Prop :=
  k.Invariant tr ∧ k.label tr = Label.secret ∧ k.HasUsage Usage.nothing tr ∧ isFresh k = true

theorem ltk_later {k : Bytes} {tr1 tr2 : ProofTrace} (hle : tr1 ≤ tr2) (h : ltk k tr1) : ltk k tr2 :=
  let h3 := lift3 hle ⟨h.1, h.2.1, h.2.2.1⟩
  ⟨h3.1, h3.2.1, h3.2.2, h.2.2.2⟩

/-- The reader's challenge: a fresh value whose `Challenge` is logged right after it. -/
def chal (r1 : Bytes) (tr : ExecTrace) : Prop :=
  ∃ p, r1 = freshAt p ∧ ActionAt tr (p + 1) (LAction.user (Action.Challenge r1 (pub "Reader")))

instance factInv : FactInv Fact where
  inv f tr := match f with
    | .Reader k id => ltk k tr ∧ id.Publishable tr
    | .Tag k id => ltk k tr ∧ id.Publishable tr
    | .Initiated r1 => r1.Publishable tr ∧ chal r1 tr.erase
  inv_later := by
    intro f tr1 tr2 hle h
    cases f with
    | Reader k id => exact ⟨ltk_later hle h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2⟩
    | Tag k id => exact ⟨ltk_later hle h.1, Bytes.Publishable.mono_fast _ _ _ hle h.2⟩
    | Initiated r1 =>
      obtain ⟨p, hp, hc⟩ := h.2
      exact ⟨Bytes.Publishable.mono_fast _ _ _ hle h.1, p, hp, actionAt_later (Trace.erase.mono tr1 tr2 hle) hc⟩

instance actInv : ActInv Action where
  inv a acts tr := match a with
    | .Challenge _ _ => ∀ y z, LAction.user (Action.Response y z) ∉ acts
    | .Alive k _ => ∃ x m, LAction.user (Action.Eq x m) ∈ acts ∧
        (x = m → ∃ y j l, ActionAt tr.erase l (LAction.user (Action.Challenge y (pub "Reader"))) ∧
          ActionAt tr.erase j (LAction.user (Action.Response k (pub "Tag"))) ∧ l < j)
    | _ => True

#tamarin_proof_invariant_ac

-- helpers on actions, known values, prefixes and tuples (design document §16)
#tamarin_proof_kit_ac

theorem hh (x : Bytes) : h(x) = node "h" [x] := TamarinDyLean.app_of_freeSym sig (by decide) _

/-- A value with the label `pub` is publishable. -/
theorem pub_label {x : Bytes} {tr : ProofTrace} (hi : x.Invariant tr) (hl : x.label tr = Label.pub) :
    x.Publishable tr :=
  ⟨hi, by rw [hl]; exact fun _ _ c => c⟩

/-- What a publishable hash gives. -/
theorem hash_inv {tr : ProofTrace} {x : Bytes} (h : (node "h" [x]).Publishable tr) :
    x.Publishable tr ∨ answered x tr.erase := by
  have hi := h.1
  rw [node_Invariant, shape_hash_eq] at hi
  exact hi.2 trivial

theorem ltk_not_pub {k : Bytes} {tr : ProofTrace} (hk : ltk k tr) (hp : k.Publishable tr) : False := by
  have hc := corrupt_of_canFlow hp.2
  rw [hk.2.1] at hc
  exact Label.not_isCorrupt_secret _ hc

theorem xor2 (a b : Bytes) : xorr(a, b) = mkXorU [a, b] := app_xorU sig_multiset sig_dh sig_xor sig_ac (by decide) [a, b]

theorem mkXor_pub {tr : ProofTrace} {args : List Bytes} (h : ∀ a ∈ args, a.Publishable tr) :
    (mkXorU args).Publishable tr := by
  rw [← mkAC_xorr]
  obtain ⟨hunit, hres, hrole, hpriv, -⟩ := sig_knownAC.of_mem (show xorrSym ∈ sig.ac by simp [sig_ac, xorrSym])
  exact mkAC_publishable hres hrole hpriv hunit h

theorem xor_pub {a b : Bytes} {tr : ProofTrace} (ha : a.Publishable tr) (hb : b.Publishable tr) :
    (xorr(a, b)).Publishable tr := by
  rw [xor2]
  exact mkXor_pub (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl | rfl) <;> assumption)

theorem pair2 (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := pair_nodeAC sig_knownAC rfl a b

theorem tuple2_inj {a b c d : Bytes} (h : ⟪a, b⟫ = ⟪c, d⟫) : a = c ∧ b = d := by
  rw [pair2, pair2] at h
  have := (node_inj h).2
  simpa using this

/-- The reader's hash is good for counting: a hash node of a pair of fresh values. -/
theorem good_hash (hd : BytesDisjoint) {r1 k : Bytes} (hr : isFresh r1 = true) (hk : isFresh k = true) :
    XGoodU (h(⟪r1, k⟫)) := by
  rw [hh, pair2]
  refine .app "h" _ (by decide) (by decide) fun a ha => ?_
  simp only [List.mem_singleton] at ha
  subst ha
  refine .app "pair" _ (by decide) (by decide) fun b hb => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact .atom _ (view_none_of_fresh hd hr)
  · exact .atom _ (view_none_of_fresh hd hk)

/-! ## The rules keep the invariant -/

theorem Setup_ok : RuleInvF Setup
    (fun _ i => (fun _ => if i = 0 then Label.secret else Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ _
  refine ⟨by simp [eventInv_mkInstance, Setup, ActInv.inv], fun tr' hle _ _ => ⟨?_, by simp [Setup]⟩⟩
  have h0 := lift3 hle (hfr 0 (by decide))
  have h1 := lift3 hle (hfr 1 (by decide))
  simp only [↓reduceIte, Nat.one_ne_zero] at h0 h1
  have hk : ltk (fr[0]) tr' := ⟨h0.1, h0.2.1, h0.2.2, (hpos 0 (by decide)).1⟩
  have hid : (fr[1]).Publishable tr' := pub_label h1.1 h1.2.1
  intro c hc
  simp only [Setup, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨hk, hid⟩
  · exact ⟨hk, hid⟩⟩

theorem reader1_ok : RuleInvF reader1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr hpos _ _
  have h0 := hfr 0 (by decide)
  have hp : reader1.r1 fr = freshAt (tr.length - 1) := by
    have := (hpos 0 (by decide)).2
    simp only [reader1] at this
    exact this
  have hlen : tr.length - 1 + 1 = tr.length := by
    have hw : (freshAt (tr.length - 1)).Invariant tr := by rw [← hp]; exact h0.1
    have := freshAt_wellFormed (Bytes.wellFormed_of_invariant _ _ hw)
    omega
  refine ⟨?_, fun tr' hle _ hlog => ⟨?_, ?_⟩⟩
  · rw [eventInv_mkInstance]
    intro a ha
    simp only [reader1, List.mem_singleton] at ha
    subst ha
    intro y z hy
    simp [reader1] at hy
  · intro c hc
    simp only [reader1, List.mem_singleton] at hc
    subst hc
    have h0' := lift3 hle h0
    refine ⟨pub_label h0'.1 h0'.2.1, tr.length - 1, hp, ?_⟩
    rw [hlen]
    exact actionAt_of_loggedAt hlog (by simp [reader1])
  · intro o ho
    simp only [reader1, List.mem_singleton] at ho
    subst ho
    have h0' := lift3 hle h0
    exact pub_label h0'.1 h0'.2.1⟩

theorem tag1_ok : RuleInvF tag1 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) := ⟨by
  intro σ hs fr tr _ _ hfr _ _ hprems
  have h1 := hprems (Prem.linear (LFact.In σ.r1)) (by simp [tag1])
  have h2 := hprems (Prem.persistent (LFact.user (Fact.Tag σ.k σ.id))) (by simp [tag1])
  simp only [Prem.fact, stateInv_In] at h1
  simp only [Prem.fact, stateInv_user] at h2
  have h2 : ltk σ.k tr ∧ σ.id.Publishable tr := h2
  have h0 := hfr 0 (by decide)
  refine ⟨by simp [eventInv_mkInstance, tag1, ActInv.inv], fun tr' hle _ hlog => ⟨by simp [tag1], ?_⟩⟩
  intro o ho
  simp only [tag1, List.mem_singleton] at ho
  subst ho
  have h0' := lift3 hle h0
  have hr2 : (tag1.r2 fr).Publishable tr' := pub_label h0'.1 h0'.2.1
  have hk := ltk_later hle h2.1
  have hid := Bytes.Publishable.mono_fast _ _ _ hle h2.2
  have hr1 := Bytes.Publishable.mono_fast _ _ _ hle h1
  refine tuple_pub (by simp) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨xor_pub hid hr2, xor_pub hr2 ?_⟩
  rw [hh]
  refine hash_publishable (tuple_InvariantAC sig_knownAC rfl (by simp) ?_) trivial ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hr1.1, hk.1⟩
  · refine ⟨tr.length, σ.r1, σ.k, rfl, actionAt_of_loggedAt hlog (by simp [tag1]), fun p hp => ?_⟩
    have := freshAt_wellFormed (Bytes.wellFormed_of_invariant _ _ (hp ▸ h1.1))
    exact this⟩

theorem reader2_ok : RuleInvF reader2 (fun _ _ => (fun _ => Label.pub, Usage.nothing)) :=
  RuleInv.toF ⟨by
    intro σ hs fr tr hwf htr _ _ hprems
    have h1 := hprems (Prem.linear (LFact.user (Fact.Initiated σ.r1))) (by simp [reader2])
    have h2 := hprems (Prem.persistent (LFact.user (Fact.Reader σ.k σ.id))) (by simp [reader2])
    have h3 := hprems (Prem.linear (LFact.In σ.xoredhash)) (by simp [reader2])
    simp only [Prem.fact, stateInv_user] at h1 h2
    simp only [Prem.fact, stateInv_In] at h3
    have h1 : σ.r1.Publishable tr ∧ chal σ.r1 tr.erase := h1
    have h2 : ltk σ.k tr ∧ σ.id.Publishable tr := h2
    refine ⟨?_, fun _ _ _ _ => ⟨by simp [reader2], by simp [reader2]⟩⟩
    rw [eventInv_mkInstance]
    intro a ha
    simp only [reader2, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · refine ⟨σ.xoredhash, xorr(σ.id, h(⟪σ.r1, σ.k⟫)), by simp [reader2], fun he => ?_⟩
      have hd := bytes_disjoint
      have gi : XGoodU σ.id := .atom _ (view_none_of_fresh hd hwf.2.2.1)
      have gH := good_hash hd hwf.1 hwf.2.1
      -- the hash is publishable: `H = (id ⊕ H) ⊕ id`
      have hH : (h(⟪σ.r1, σ.k⟫)).Publishable tr := by
        rw [he, xor2] at h3
        rw [xor_cancelU gi gH]
        refine mkXor_pub ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro y (rfl | rfl)
        · exact h3
        · exact h2.2
      rw [hh] at hH
      rcases hash_inv hH with hp | ⟨j, r1', k', he', hR, hfr⟩
      · exact (ltk_not_pub h2.1 (tuple_args_publishableAC sig_knownAC rfl hp (by simp) σ.k (by simp))).elim
      obtain ⟨rfl, rfl⟩ := tuple2_inj he'
      obtain ⟨p, hp, hc⟩ := h1.2
      have hpj := hfr p hp
      refine ⟨σ.r1, j, p + 1, hc, hR, ?_⟩
      rcases Nat.lt_or_ge (p + 1) j with hlt | hge
      · exact hlt
      · exfalso
        have hpj' : p + 1 = j := by omega
        obtain ⟨ri, hri, -, hnr⟩ := act_inv htr hc
        obtain ⟨ri', hri', hmem'⟩ := hR
        rw [hpj'] at hri
        obtain rfl := eventLoggedAt_unique hri hri'
        exact hnr _ _ hmem'
    · trivial⟩

theorem rules_ok : ∀ r ∈ rules, ∃ L : r.Vars → Nat → (Bytes → Label) × Usage, RuleInvF r L := by
  intro r hr
  rcases mem_rules hr with rfl | rfl | rfl | rfl
  · exact ⟨_, Setup_ok⟩
  · exact ⟨_, reader1_ok⟩
  · exact ⟨_, tag1_ok⟩
  · exact ⟨_, reader2_ok⟩

/-! ## The lemma -/

/-- **`recentalive_tag`**, proven with Bob DyLean's methodology: the reader's check holds (a
    restriction), so a tag answered its challenge with the reader's key, after the challenge and
    before `Alive`. -/
theorem recentalive_tag_proof : recentalive_tag := by
  intro tr h _ hres x i hi
  obtain ⟨trP, rfl, hinv⟩ := reachable_invariantF rules rules_ok tr h
  obtain ⟨ri, hri, -, z, m, hmem, hall⟩ := act_inv hinv hi
  obtain ⟨y, j, l, hl, hj, hlj⟩ := hall (hres.1 _ _ i ⟨ri, hri, hmem⟩)
  rw [Trace.erase_prefix] at hl hj
  obtain ⟨hli, hl⟩ := actionAt_prefix hl
  obtain ⟨hji, hj⟩ := actionAt_prefix hj
  exact ⟨y, j, l, ⟨⟨hl, hj⟩, hlj⟩, hji⟩

end KCL07
