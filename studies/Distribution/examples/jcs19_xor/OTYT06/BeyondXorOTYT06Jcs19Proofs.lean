/-
  Beyond Tamarin (improvement item 20, D267): `helping_reader_start`, `helping_keys_disjoint_challenge`
  and `helping_keys_disjoint_DD` of `examples/jcs19-xor/OTYT06.spthy`, on which Tamarin times out within
  the corpus's limits (`results/replay.tsv` status `tamarin-timeout`), with the origins of stored facts
  of `XorOTYT06Jcs19Proofs` (the origin kit, D82), without hypotheses (D70); listed in
  the historical `beyond.tsv` inventory.

  A `Reader` fact descends from the one `Setup` (`helping_reader_start`, as `helping_tag_start`).
  Keys are fresh values of `Setup` and `reader2`, challenges of `reader1`, and fresh values of
  differently named rules differ (`helping_keys_disjoint_challenge`). The second argument of a stored
  `Reader` fact is the fresh value of the step that stored it, so a `kp` names one `Reader` entry,
  which one `reader2` step consumes (`helping_keys_disjoint_DD`).
-/
import Distribution.examples.jcs19_xor.OTYT06.Theory
import Distribution.examples.jcs19_xor.OTYT06.XorOTYT06Jcs19Proofs

open DY Tamarin
open Tamarin.Notation

namespace OTYT06

/-! ## More helping lemmas (beyond Tamarin) -/

section MoreOrigins

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- The second argument of a stored `Reader` fact is the fresh value of the step that stored it, so
    two stored `Reader` facts with the same second argument are one entry. -/
theorem reader_kp_unique {u u' : Nat} {k k' kp : Bytes} (hu : es[u]? = some (.st (.user (Fact.Reader k kp))))
    (hu' : es[u']? = some (.st (.user (Fact.Reader k' kp)))) : u = u' := by
  rcases origin_Reader hes hu with ⟨p, σ, hs, h, rfl, -, hk⟩ | ⟨p, σ, hs, h, rfl, -, hk⟩ <;>
    rcases origin_Reader hes hu' with ⟨p', σ', hs', h', rfl, -, hk'⟩ | ⟨p', σ', hs', h', rfl, -, hk'⟩
  · have e1 : kp = freshValue (p.length + 0) 32 := by rw [← hk]; exact freshVec_get p.length Setup.nFresh 0 (by decide)
    have e2 : kp = freshValue (p'.length + 0) 32 := by rw [← hk']; exact freshVec_get p'.length Setup.nFresh 0 (by decide)
    obtain ⟨hp, -, -⟩ := h.fresh_unique rule_names_nodup h' (by decide) (by decide) (e1.symm.trans e2)
    rw [hp]
  · have e1 : kp = freshValue (p.length + 0) 32 := by rw [← hk]; exact freshVec_get p.length Setup.nFresh 0 (by decide)
    have e2 : kp = freshValue (p'.length + 0) 32 := by rw [← hk']; exact freshVec_get p'.length reader2.nFresh 0 (by decide)
    exact absurd (e1.symm.trans e2) (h.fresh_ne rule_names_nodup h' (by decide) (by decide) (by decide))
  · have e1 : kp = freshValue (p.length + 0) 32 := by rw [← hk]; exact freshVec_get p.length reader2.nFresh 0 (by decide)
    have e2 : kp = freshValue (p'.length + 0) 32 := by rw [← hk']; exact freshVec_get p'.length Setup.nFresh 0 (by decide)
    exact absurd (e1.symm.trans e2) (h.fresh_ne rule_names_nodup h' (by decide) (by decide) (by decide))
  · have e1 : kp = freshValue (p.length + 0) 32 := by rw [← hk]; exact freshVec_get p.length reader2.nFresh 0 (by decide)
    have e2 : kp = freshValue (p'.length + 0) 32 := by rw [← hk']; exact freshVec_get p'.length reader2.nFresh 0 (by decide)
    obtain ⟨hp, -, -⟩ := h.fresh_unique rule_names_nodup h' (by decide) (by decide) (e1.symm.trans e2)
    rw [hp]

/-- A `Reader` fact descends from the step of `Setup` that generated its first argument. -/
theorem reader_setup : ∀ u : Nat, ∀ {k kp : Bytes}, es[u]? = some (.st (.user (Fact.Reader k kp))) →
    ∃ p σ hs, StepAt rules es p Setup σ hs ∧ k = Setup.k (freshVec p.length Setup.nFresh) ∧
      p.length + Setup.nFresh < u := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
    intro k kp hu
    rcases origin_Reader hes hu with ⟨p, σ, hs, h, rfl, hk, -⟩ | ⟨p, σ, hs, h, rfl, hk, -⟩
    · exact ⟨p, σ, hs, h, hk.symm, by omega⟩
    · obtain ⟨u', hu', hst⟩ := reader2.premAt_1 h
      obtain ⟨p', σ', hs', h', hk', hlt⟩ := ih u' (by omega) hst
      exact ⟨p', σ', hs', h', hk ▸ hk', by omega⟩

/-- Two steps of `reader2` with the same `kp` are one step: both consume its `Reader` fact. -/
theorem reader2_unique_kp (hl : LinearE es) {p p' : List (Entry Fact Action)} {σ σ' : reader2.Vars}
    {hs hs' : List Nat} (h1 : StepAt rules es p reader2 σ hs) (h2 : StepAt rules es p' reader2 σ' hs')
    (hk : σ.kp = σ'.kp) : p.length = p'.length := by
  have hln : hs.length = 3 := by have := h1.checks.1; simpa [reader2] using this
  have hln' : hs'.length = 3 := by have := h2.checks.1; simpa [reader2] using this
  match hs, hln, hs', hln', h1, h2 with
  | [u0, u1, u2], _, [v0, v1, v2], _, h1, h2 =>
    obtain ⟨-, hu⟩ := h1.prem _ (List.getElem_mem (n := 1) (by simp [reader2]))
    obtain ⟨-, hv⟩ := h2.prem _ (List.getElem_mem (n := 1) (by simp [reader2]))
    simp only [reader2, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_succ, List.getElem_cons_zero,
      Prem.fact] at hu hv
    rw [← hk] at hv
    have huv : u1 = v1 := reader_kp_unique hes hu hv
    subst huv
    exact StepAt.same_of_linear hl h1 h2 (k := 1) (u := u1)
      (by simp [Rule.instAt, mkInstance, reader2, Prem.isLinear])
      (by simp [Rule.instAt, mkInstance, reader2, Prem.isLinear])

/-- Every `KeyS` is the fresh value of a step of `Setup` or `reader2`. -/
theorem keyS_step {i : Nat} {y : Bytes} (hd : TraceDisjoint Fact Action)
    (hi : ActionAt (build es) i (.user (Action.KeyS y))) : ∃ p, KeyStep es p ∧ y = freshValue (p.length + 0) 32 := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Setup, reader1, tag1, reader2, tag2, desynchronized] at hact
  · exact ⟨pre, .inl ⟨σ, hs, hstep⟩, by rw [hact]; exact freshVec_get pre.length Setup.nFresh 0 (by decide)⟩
  · obtain ⟨u1, -, h1⟩ := reader2.premAt_1 hstep
    rcases hact with rfl | rfl | rfl
    · obtain ⟨p0, σ0, hs0, h0, hk0, -⟩ := reader_setup hes u1 h1
      exact ⟨p0, .inl ⟨σ0, hs0, h0⟩, by rw [hk0]; exact freshVec_get p0.length Setup.nFresh 0 (by decide)⟩
    · exact ⟨pre, .inr ⟨σ, hs, hstep⟩, freshVec_get pre.length reader2.nFresh 0 (by decide)⟩
    · exact reader_kp hes h1

/-- Every challenge `Ch` is the fresh value of a step of `reader1`. -/
theorem ch_step {i : Nat} {c : Bytes} (hd : TraceDisjoint Fact Action)
    (hi : ActionAt (build es) i (.user (Action.Ch c))) :
    ∃ p1 σ1 hs1, StepAt rules es p1 reader1 σ1 hs1 ∧ c = freshValue (p1.length + 0) 32 := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Setup, reader1, tag1, reader2, tag2, desynchronized] at hact
  · exact ⟨pre, σ, hs, hstep, by rw [hact]; exact freshVec_get pre.length reader1.nFresh 0 (by decide)⟩
  · obtain ⟨⟨p1, σ1, hs1, h1, hr1⟩, -, -⟩ := reader2_vals hes hstep
    exact ⟨p1, σ1, hs1, h1, by rw [hact]; exact hr1⟩

end MoreOrigins

/-- **`helping_reader_start`**: a reader's state descends from the step of `Setup` that generated
    its key, which logged `Setup(k)` before. -/
theorem helping_reader_start_proof : helping_reader_start := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr _ _ x y k hk
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es k _).1 hk
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Setup, reader1, tag1, reader2, tag2, desynchronized] at hact
  obtain ⟨rfl, rfl⟩ := hact
  obtain ⟨u, hu, hst⟩ := reader2.premAt_1 hstep
  obtain ⟨p, σ0, hs0, h0, hk0, hlt⟩ := reader_setup hes u hst
  refine ⟨p.length + Setup.nFresh, (actionAt_build hd es _ _).2 ⟨_, h0.event, ?_⟩, by omega⟩
  simp [Rule.instAt, mkInstance, Setup, hk0]

/-- **`helping_keys_disjoint_challenge`**: keys are fresh values of `Setup` and `reader2`,
    challenges of `reader1`. -/
theorem helping_keys_disjoint_challenge_proof : helping_keys_disjoint_challenge := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr _ _ x c i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨p, hp, rfl⟩ := keyS_step hes hd hi
  obtain ⟨p1, σ1, hs1, h1, rfl⟩ := ch_step hes hd hj
  exact keyStep_ne hp h1

/-- **`helping_keys_disjoint_DD`**: `KeyD(kp)` names the `Reader` fact that its `reader2` step
    consumed, so two steps with the same `kp` are one. -/
theorem helping_keys_disjoint_DD_proof : helping_keys_disjoint_DD := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr hlin _ x y i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  have hl := (linear_build hd es).1 hlin
  have origin : ∀ {i : Nat} {x : Bytes}, ActionAt (build es) i (.user (Action.KeyD x)) →
      ∃ p σ hs, StepAt rules es p reader2 σ hs ∧ i = p.length + reader2.nFresh ∧ x = σ.kp := by
    intro i x hi
    obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
    obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
    rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Setup, reader1, tag1, reader2, tag2, desynchronized] at hact
    exact ⟨pre, σ, hs, hstep, rfl, hact⟩
  obtain ⟨p, σ, hs, h, rfl, rfl⟩ := origin hi
  obtain ⟨p', σ', hs', h', rfl, rfl⟩ := origin hj
  by_cases he : σ.kp = σ'.kp
  · left
    rw [reader2_unique_kp hes hl h h' he]
  · exact .inr he

end OTYT06
