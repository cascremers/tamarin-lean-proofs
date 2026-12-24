/-
  Beyond Tamarin (improvement item 20, D267): `helping_keys_disjoint_XS` and `helping_tag_start` of
  `examples/csf26-ac/jcs19-xor-UD/LD07.spthy` (and, at the end, `helping_reader_start` and
  `helping_keys_disjoint_challenge`, `_DD`, `_XX`, `_OutX`, as in `Distribution/examples/jcs19_xor/LD07/BeyondXorLD07Proofs.lean`), the copy of `jcs19-xor/LD07` whose exclusive or is the
  user-defined AC symbol `xorr` with unit `zeroo`, on which Tamarin times out within the corpus's limits
  (`results/replay.tsv` status `tamarin-timeout`; it verifies the first two of the builtin original). The
  proof of `Distribution/examples/jcs19_xor/LD07/XorLD07Proofs.lean` ported: `xorr` is `mkXorU` (`app_xorU`), and a sum of two
  fresh values is no fresh value (`xor2_ne_atomU`, design document §14 item 38, D206). Without
  hypotheses (D70); listed in the historical `beyond.tsv` inventory. The original's description follows.
-/
/-
  Design document §16: the lemmas `helping_keys_disjoint_XS` and `helping_tag_start` of
  `examples/jcs19-xor/LD07.spthy` (the RFID protocol LD07 of the journal: the reader sends its next
  key as `kp ⊕ k1`), proven without hypotheses, from the origins of stored facts
  (`TamarinDyLean/Traces/Origin.lean`, the origin kit, D82) and the parities of sums
  (`TamarinDyLean/ProtocolProofs/XorNormal.lean`).

  Every key of a `Reader` fact and every challenge of an `Initiated` fact is a fresh value, so
  `kp ⊕ r1` is a sum of two atoms, never a key (`XS`); a tag's state descends from the one
  `Setup`, which logged `Setup(k)` before (`helping_tag_start`).
-/
import Distribution.examples.csf26_ac.jcs19_xor_UD.LD07.BeyondACXorLD07
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.XorNormal
import TamarinDyLean.ProtocolProofs.ACXorNormal

open DY Tamarin
open Tamarin.Notation

namespace LD07

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

-- origins of stored facts and their uniqueness (D82)
#tamarin_origin_kit

theorem xor2 (a b : Bytes) : xorr(a, b) = mkXorU [a, b] := app_xorU sig_multiset sig_dh sig_xor sig_ac (by decide) [a, b]

theorem rnd_atom (t : Nat) : (freshValue t 32).view? AppF = none := bytes_disjoint.app_rnd t 32

section Origins

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- Both arguments of a `Reader` fact are fresh values. -/
theorem reader_fresh : ∀ u : Nat, ∀ {k kp : Bytes}, es[u]? = some (.st (.user (Fact.Reader k kp))) →
    (∃ t, k = freshValue t 32) ∧ ∃ t, kp = freshValue t 32 := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
    intro k kp hu
    rcases origin_Reader hes hu with ⟨p, σ, hs, h, rfl, hk, hkp⟩ | ⟨p, σ, hs, h, rfl, hk, hkp⟩
    · exact ⟨⟨p.length + 0, by rw [← hk]; exact freshVec_get p.length Setup.nFresh 0 (by decide)⟩,
        ⟨p.length + 1, by rw [← hkp]; exact freshVec_get p.length Setup.nFresh 1 (by decide)⟩⟩
    · obtain ⟨u', hu', hst⟩ := reader2.premAt_1 h
      exact ⟨by rw [← hk]; exact (ih u' (by omega) hst).1,
        ⟨p.length + 0, by rw [← hkp]; exact freshVec_get p.length reader2.nFresh 0 (by decide)⟩⟩

/-- The values of a step of `reader2` are fresh values. -/
theorem reader2_fresh {p : List (Entry Fact Action)} {σ : reader2.Vars} {hs : List Nat}
    (h : StepAt rules es p reader2 σ hs) :
    (∃ t, σ.r1 = freshValue t 32) ∧ (∃ t, σ.k = freshValue t 32) ∧ ∃ t, σ.kp = freshValue t 32 := by
  obtain ⟨u0, -, h0⟩ := reader2.premAt_0 h
  obtain ⟨u1, -, h1⟩ := reader2.premAt_1 h
  obtain ⟨p1, σ1, hs1, -, -, hr⟩ := origin_Initiated hes h0
  exact ⟨⟨p1.length + 0, by rw [← hr]; exact freshVec_get p1.length reader1.nFresh 0 (by decide)⟩,
    reader_fresh hes u1 h1⟩

/-- A `Tag` fact descends from the step of `Setup` that generated its first argument. -/
theorem tag_setup : ∀ u : Nat, ∀ {k x : Bytes}, es[u]? = some (.st (.user (Fact.Tag k x))) →
    ∃ p σ hs, StepAt rules es p Setup σ hs ∧ k = Setup.k0 (freshVec p.length Setup.nFresh) ∧
      p.length + Setup.nFresh < u := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
    intro k x hu
    rcases origin_Tag hes hu with ⟨p, σ, hs, h, rfl, hk, -⟩ | ⟨p, σ, hs, h, rfl, hk, -⟩ |
        ⟨p, σ, hs, h, rfl, hk, -⟩
    · exact ⟨p, σ, hs, h, hk.symm, by omega⟩
    · obtain ⟨u', hu', hst⟩ := tag1.premAt_1 h
      obtain ⟨p', σ', hs', h', hk', hlt⟩ := ih u' (by omega) hst
      exact ⟨p', σ', hs', h', hk ▸ hk', by omega⟩
    · obtain ⟨u', hu', hst⟩ := tag2.premAt_1 h
      obtain ⟨p', σ', hs', h', hk', hlt⟩ := ih u' (by omega) hst
      exact ⟨p', σ', hs', h', hk ▸ hk', by omega⟩

theorem keyX_origin {i : Nat} {x : Bytes} (hd : TraceDisjoint Fact Action)
    (hi : ActionAt (build es) i (.user (Action.KeyX x))) :
    ∃ p σ hs, StepAt rules es p reader2 σ hs ∧ x = xorr(σ.kp, σ.r1) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Setup, reader1, tag1, reader2, tag2, desynchronized] at hact
  exact ⟨pre, σ, hs, hstep, hact⟩

/-- Every `KeyS` is a fresh value. -/
theorem keyS_fresh {i : Nat} {y : Bytes} (hd : TraceDisjoint Fact Action)
    (hi : ActionAt (build es) i (.user (Action.KeyS y))) : ∃ t, y = freshValue t 32 := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Setup, reader1, tag1, reader2, tag2, desynchronized] at hact
  · rcases hact with rfl | rfl
    · exact ⟨pre.length + 0, freshVec_get pre.length Setup.nFresh 0 (by decide)⟩
    · exact ⟨pre.length + 1, freshVec_get pre.length Setup.nFresh 1 (by decide)⟩
  · obtain ⟨-, hk, hkp⟩ := reader2_fresh hes hstep
    rcases hact with rfl | rfl | rfl
    · exact hk
    · exact ⟨pre.length + 0, freshVec_get pre.length reader2.nFresh 0 (by decide)⟩
    · exact hkp

end Origins

/-- **`helping_keys_disjoint_XS`**: `xorr(kp, r1)` is a sum of two fresh values, never a fresh value. -/
theorem helping_keys_disjoint_XS_proof : helping_keys_disjoint_XS := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr _ _ x y i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨p, σ, hs, h, rfl⟩ := keyX_origin hes hd hi
  obtain ⟨⟨t1, hr1⟩, -, ⟨t2, hkp⟩⟩ := reader2_fresh hes h
  obtain ⟨t, rfl⟩ := keyS_fresh hes hd hj
  rw [xor2, hr1, hkp]
  exact xor2_ne_atomU (rnd_atom _) (rnd_atom _) (rnd_atom _)

/-- **`helping_tag_start`**: a tag's state descends from the step of `Setup` that generated its
    key, which logged `Setup(k)` before. -/
theorem helping_tag_start_proof : helping_tag_start := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr _ _ x y k hk
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es k _).1 hk
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Setup, reader1, tag1, reader2, tag2, desynchronized] at hact
  obtain ⟨rfl, rfl⟩ := hact
  obtain ⟨u, hu, hst⟩ := tag1.premAt_1 hstep
  obtain ⟨p, σ0, hs0, h0, hk0, hlt⟩ := tag_setup hes u hst
  refine ⟨p.length + Setup.nFresh, (actionAt_build hd es _ _).2 ⟨_, h0.event, ?_⟩, by omega⟩
  simp [Rule.instAt, mkInstance, Setup, hk0]

/-! ## More helping lemmas (beyond Tamarin) -/

section MoreOrigins

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- A key: a fresh value of the step of `Setup` (either of its two) or of a step of `reader2`. -/
def KeyVal (es : List (Entry Fact Action)) (y : Bytes) : Prop :=
  (∃ p σ hs, StepAt rules es p Setup σ hs ∧ (y = freshValue (p.length + 0) 32 ∨ y = freshValue (p.length + 1) 32)) ∨
  (∃ p σ hs, StepAt rules es p reader2 σ hs ∧ y = freshValue (p.length + 0) 32)

omit hes in
theorem keyVal_fresh {y : Bytes} (h : KeyVal es y) : ∃ t, y = freshValue t 32 := by
  rcases h with ⟨p, -, -, -, e | e⟩ | ⟨p, -, -, -, e⟩ <;> exact ⟨_, e⟩

omit hes in
/-- A key is no challenge (the fresh value of a step of `reader1`). -/
theorem keyVal_ne {y : Bytes} (h : KeyVal es y) {p1 : List (Entry Fact Action)} {σ1 : reader1.Vars}
    {hs1 : List Nat} (h1 : StepAt rules es p1 reader1 σ1 hs1) : y ≠ freshValue (p1.length + 0) 32 := by
  rcases h with ⟨p, σ, hs, h, rfl | rfl⟩ | ⟨p, σ, hs, h, rfl⟩
  · exact h.fresh_ne rule_names_nodup h1 (i := 0) (j := 0) (by decide) (by decide) (by decide)
  · exact h.fresh_ne rule_names_nodup h1 (i := 1) (j := 0) (by decide) (by decide) (by decide)
  · exact h.fresh_ne rule_names_nodup h1 (i := 0) (j := 0) (by decide) (by decide) (by decide)

/-- A `Reader` fact descends from the step of `Setup` that generated its first argument. -/
theorem reader_setup : ∀ u : Nat, ∀ {k kp : Bytes}, es[u]? = some (.st (.user (Fact.Reader k kp))) →
    ∃ p σ hs, StepAt rules es p Setup σ hs ∧ k = Setup.k0 (freshVec p.length Setup.nFresh) ∧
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

/-- The second argument of a stored `Reader` fact is the fresh value of the step that stored it. -/
theorem reader_kp_val {u : Nat} {k kp : Bytes} (hu : es[u]? = some (.st (.user (Fact.Reader k kp)))) :
    (∃ p σ hs, StepAt rules es p Setup σ hs ∧ u = p.length + Setup.nFresh + 1 ∧ kp = freshValue (p.length + 1) 32) ∨
    (∃ p σ hs, StepAt rules es p reader2 σ hs ∧ u = p.length + reader2.nFresh + 1 ∧
      kp = freshValue (p.length + 0) 32) := by
  rcases origin_Reader hes hu with ⟨p, σ, hs, h, rfl, -, hk⟩ | ⟨p, σ, hs, h, rfl, -, hk⟩
  · exact .inl ⟨p, σ, hs, h, rfl, by rw [← hk]; exact freshVec_get p.length Setup.nFresh 1 (by decide)⟩
  · exact .inr ⟨p, σ, hs, h, rfl, by rw [← hk]; exact freshVec_get p.length reader2.nFresh 0 (by decide)⟩

theorem reader_kp_key {u : Nat} {k kp : Bytes} (hu : es[u]? = some (.st (.user (Fact.Reader k kp)))) :
    KeyVal es kp := by
  rcases reader_kp_val hes hu with ⟨p, σ, hs, h, -, e⟩ | ⟨p, σ, hs, h, -, e⟩
  · exact .inl ⟨p, σ, hs, h, .inr e⟩
  · exact .inr ⟨p, σ, hs, h, e⟩

/-- Two stored `Reader` facts with the same second argument are one entry. -/
theorem reader_kp_unique {u u' : Nat} {k k' kp : Bytes} (hu : es[u]? = some (.st (.user (Fact.Reader k kp))))
    (hu' : es[u']? = some (.st (.user (Fact.Reader k' kp)))) : u = u' := by
  rcases reader_kp_val hes hu with ⟨p, σ, hs, h, rfl, e1⟩ | ⟨p, σ, hs, h, rfl, e1⟩ <;>
    rcases reader_kp_val hes hu' with ⟨p', σ', hs', h', rfl, e2⟩ | ⟨p', σ', hs', h', rfl, e2⟩
  · obtain ⟨hp, -, -⟩ := h.fresh_unique rule_names_nodup h' (i := 1) (j := 1) (by decide) (by decide) (e1.symm.trans e2)
    rw [hp]
  · exact absurd (e1.symm.trans e2) (h.fresh_ne rule_names_nodup h' (i := 1) (j := 0) (by decide) (by decide) (by decide))
  · exact absurd (e1.symm.trans e2) (h.fresh_ne rule_names_nodup h' (i := 0) (j := 1) (by decide) (by decide) (by decide))
  · obtain ⟨hp, -, -⟩ := h.fresh_unique rule_names_nodup h' (i := 0) (j := 0) (by decide) (by decide) (e1.symm.trans e2)
    rw [hp]

/-- The values of a step of `reader2`: its challenge and its keys. -/
theorem reader2_vals {p : List (Entry Fact Action)} {σ : reader2.Vars} {hs : List Nat}
    (h : StepAt rules es p reader2 σ hs) :
    (∃ p1 σ1 hs1, StepAt rules es p1 reader1 σ1 hs1 ∧ σ.r1 = freshValue (p1.length + 0) 32) ∧
    KeyVal es σ.kp ∧ KeyVal es σ.k := by
  obtain ⟨u0, -, h0⟩ := reader2.premAt_0 h
  obtain ⟨u1, -, h1⟩ := reader2.premAt_1 h
  obtain ⟨p1, σ1, hs1, hst1, -, hr⟩ := origin_Initiated hes h0
  obtain ⟨p0, σ0, hs0, h0', hk0, -⟩ := reader_setup hes u1 h1
  refine ⟨⟨p1, σ1, hs1, hst1, ?_⟩, reader_kp_key hes h1, .inl ⟨p0, σ0, hs0, h0', .inl ?_⟩⟩
  · rw [← hr]; exact freshVec_get p1.length reader1.nFresh 0 (by decide)
  · rw [hk0]; exact freshVec_get p0.length Setup.nFresh 0 (by decide)

/-- Two steps of `reader2` with the same challenge are one step: both consume its `Initiated`. -/
theorem reader2_unique_r1 (hl : LinearE es) {p p' : List (Entry Fact Action)} {σ σ' : reader2.Vars}
    {hs hs' : List Nat} (h1 : StepAt rules es p reader2 σ hs) (h2 : StepAt rules es p' reader2 σ' hs')
    (hk : σ.r1 = σ'.r1) : p.length = p'.length := by
  have hln : hs.length = 3 := by have := h1.checks.1; simpa [reader2] using this
  have hln' : hs'.length = 3 := by have := h2.checks.1; simpa [reader2] using this
  match hs, hln, hs', hln', h1, h2 with
  | [u0, u1, u2], _, [v0, v1, v2], _, h1, h2 =>
    obtain ⟨-, hu⟩ := h1.prem _ (List.getElem_mem (n := 0) (by simp [reader2]))
    obtain ⟨-, hv⟩ := h2.prem _ (List.getElem_mem (n := 0) (by simp [reader2]))
    simp only [reader2, List.zip_cons_cons, List.zip_nil_right, List.getElem_cons_zero,
      Prem.fact] at hu hv
    rw [← hk] at hv
    have huv : u0 = v0 := same_Initiated_0 hes hl hu hv
    subst huv
    exact StepAt.same_of_linear hl h1 h2 (k := 0) (u := u0)
      (by simp [Rule.instAt, mkInstance, reader2, Prem.isLinear])
      (by simp [Rule.instAt, mkInstance, reader2, Prem.isLinear])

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

/-- Every `KeyS` is a key. -/
theorem keyS_val {i : Nat} {y : Bytes} (hd : TraceDisjoint Fact Action)
    (hi : ActionAt (build es) i (.user (Action.KeyS y))) : KeyVal es y := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Setup, reader1, tag1, reader2, tag2, desynchronized] at hact
  · rcases hact with rfl | rfl
    · exact .inl ⟨pre, σ, hs, hstep, .inl (freshVec_get pre.length Setup.nFresh 0 (by decide))⟩
    · exact .inl ⟨pre, σ, hs, hstep, .inr (freshVec_get pre.length Setup.nFresh 1 (by decide))⟩
  · obtain ⟨-, hkp, hk⟩ := reader2_vals hes hstep
    rcases hact with rfl | rfl | rfl
    · exact hk
    · exact .inr ⟨pre, σ, hs, hstep, freshVec_get pre.length reader2.nFresh 0 (by decide)⟩
    · exact hkp

/-- Every challenge `Ch` is the fresh value of a step of `reader1`. -/
theorem ch_step {i : Nat} {c : Bytes} (hd : TraceDisjoint Fact Action)
    (hi : ActionAt (build es) i (.user (Action.Ch c))) :
    ∃ p1 σ1 hs1, StepAt rules es p1 reader1 σ1 hs1 ∧ c = freshValue (p1.length + 0) 32 := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Setup, reader1, tag1, reader2, tag2, desynchronized] at hact
  · exact ⟨pre, σ, hs, hstep, by rw [hact]; exact freshVec_get pre.length reader1.nFresh 0 (by decide)⟩
  · obtain ⟨⟨p1, σ1, hs1, h1, hr1⟩, -, -⟩ := reader2_vals hes hstep
    exact ⟨p1, σ1, hs1, h1, by rw [hact]; exact hr1⟩

theorem keyX_step {i : Nat} {x : Bytes} (hd : TraceDisjoint Fact Action)
    (hi : ActionAt (build es) i (.user (Action.KeyX x))) :
    ∃ p σ hs, StepAt rules es p reader2 σ hs ∧ i = p.length + reader2.nFresh ∧ x = xorr(σ.kp, σ.r1) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Setup, reader1, tag1, reader2, tag2, desynchronized] at hact
  exact ⟨pre, σ, hs, hstep, rfl, hact⟩

theorem outK_step {i : Nat} {x : Bytes} (hd : TraceDisjoint Fact Action)
    (hi : ActionAt (build es) i (.user (Action.OutK x))) :
    ∃ p σ hs, StepAt rules es p reader2 σ hs ∧ i = p.length + reader2.nFresh ∧
      x = xorr(reader2.k1 (freshVec p.length reader2.nFresh), σ.kp) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Setup, reader1, tag1, reader2, tag2, desynchronized] at hact
  exact ⟨pre, σ, hs, hstep, rfl, hact⟩

theorem keyD_step {i : Nat} {x : Bytes} (hd : TraceDisjoint Fact Action)
    (hi : ActionAt (build es) i (.user (Action.KeyD x))) :
    ∃ p σ hs, StepAt rules es p reader2 σ hs ∧ i = p.length + reader2.nFresh ∧ x = σ.kp := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Setup, reader1, tag1, reader2, tag2, desynchronized] at hact
  exact ⟨pre, σ, hs, hstep, rfl, hact⟩

end MoreOrigins

/-- **`helping_reader_start`**: a reader's state descends from the step of `Setup` that generated
    its key, which logged `Setup(k)` before. -/
theorem helping_reader_start_proof : helping_reader_start := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr _ _ x y k hk
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es k _).1 hk
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Setup, reader1, tag1, reader2, tag2, desynchronized] at hact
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
  obtain ⟨p1, σ1, hs1, h1, rfl⟩ := ch_step hes hd hj
  exact keyVal_ne (keyS_val hes hd hi) h1

/-- **`helping_keys_disjoint_DD`**: `KeyD(kp)` names the `Reader` fact that its `reader2` step
    consumed, so two steps with the same `kp` are one. -/
theorem helping_keys_disjoint_DD_proof : helping_keys_disjoint_DD := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr hlin _ x y i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  have hl := (linear_build hd es).1 hlin
  obtain ⟨p, σ, hs, h, rfl, rfl⟩ := keyD_step hes hd hi
  obtain ⟨p', σ', hs', h', rfl, rfl⟩ := keyD_step hes hd hj
  by_cases he : σ.kp = σ'.kp
  · left
    rw [reader2_unique_kp hes hl h h' he]
  · exact .inr he

/-- **`helping_keys_disjoint_XX`**: equal sums `kp ⊕ r1` have the same challenge (a key is no
    challenge), and the challenge's `Initiated` is consumed once. -/
theorem helping_keys_disjoint_XX_proof : helping_keys_disjoint_XX := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr hlin _ x y i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  have hl := (linear_build hd es).1 hlin
  obtain ⟨p, σ, hs, h, rfl, rfl⟩ := keyX_step hes hd hi
  obtain ⟨p', σ', hs', h', rfl, rfl⟩ := keyX_step hes hd hj
  obtain ⟨⟨p1, σ1, hs1, h1, hr1⟩, hkp, -⟩ := reader2_vals hes h
  obtain ⟨⟨p1', σ1', hs1', h1', hr1'⟩, hkp', -⟩ := reader2_vals hes h'
  obtain ⟨t, et⟩ := keyVal_fresh hkp
  obtain ⟨t', et'⟩ := keyVal_fresh hkp'
  by_cases he : xorr(σ.kp, σ.r1) = xorr(σ'.kp, σ'.r1)
  · left
    have hne' : σ'.kp ≠ σ'.r1 := by rw [hr1']; exact keyVal_ne hkp' h1'
    simp only [xor2] at he
    rcases xor2_eq_xor2U (by rw [et]; exact rnd_atom _) (by rw [hr1]; exact rnd_atom _) (by rw [et']; exact rnd_atom _)
        (by rw [hr1']; exact rnd_atom _) hne' he with ⟨-, e⟩ | ⟨e, -⟩
    · rw [reader2_unique_r1 hes hl h h' e]
    · exact absurd (e.trans hr1') (keyVal_ne hkp h1')
  · exact .inr he

/-- **`helping_keys_disjoint_OutX`**: `kp ⊕ k1` (two keys) is never a sum `kp' ⊕ r1'` of a key and a
    challenge. -/
theorem helping_keys_disjoint_OutX_proof : helping_keys_disjoint_OutX := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr _ _ x y i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨p, σ, hs, h, -, rfl⟩ := outK_step hes hd hi
  obtain ⟨p', σ', hs', h', -, rfl⟩ := keyX_step hes hd hj
  obtain ⟨-, hkp, -⟩ := reader2_vals hes h
  obtain ⟨⟨p1', σ1', hs1', h1', hr1'⟩, hkp', -⟩ := reader2_vals hes h'
  obtain ⟨t, et⟩ := keyVal_fresh hkp
  obtain ⟨t', et'⟩ := keyVal_fresh hkp'
  have hk1 : reader2.k1 (freshVec p.length reader2.nFresh) = freshValue (p.length + 0) 32 :=
    freshVec_get p.length reader2.nFresh 0 (by decide)
  have hk1v : KeyVal es (freshValue (p.length + 0) 32) := .inr ⟨p, σ, hs, h, rfl⟩
  right
  intro he
  have hne' : σ'.kp ≠ σ'.r1 := by rw [hr1']; exact keyVal_ne hkp' h1'
  simp only [xor2, hk1] at he
  rcases xor2_eq_xor2U (rnd_atom _) (by rw [et]; exact rnd_atom _) (by rw [et']; exact rnd_atom _)
      (by rw [hr1']; exact rnd_atom _) hne' he with ⟨-, e⟩ | ⟨e, -⟩
  · exact keyVal_ne hkp h1' (e.trans hr1')
  · exact keyVal_ne hk1v h1' (e.trans hr1')

end LD07
