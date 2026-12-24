/-
  Beyond Tamarin (improvement item 20, D267): `helping_keys_disjoint_XS`, `helping_keys_disjoint_XX`,
  `helping_keys_disjoint_OutX` and `helping_tag_start` of `examples/csf26-ac/jcs19-xor-UD/OTYT06.spthy`
  (and, at the end, `helping_reader_start`, `helping_keys_disjoint_challenge` and
  `helping_keys_disjoint_DD`, as in `Distribution/examples/jcs19_xor/OTYT06/BeyondXorOTYT06Jcs19Proofs.lean`),
  the copy of `jcs19-xor/OTYT06` whose exclusive or is the user-defined AC symbol `xorr` with unit
  `zeroo`, on which Tamarin times out within the corpus's limits (`results/replay.tsv` status
  `tamarin-timeout`; it verifies the first four of the builtin original). The proof of
  `Distribution/examples/jcs19_xor/OTYT06/XorOTYT06Jcs19Proofs.lean` ported: `xorr` is `mkXorU` (`app_xorU`), with
  `xor2_ne_atomU` and `xor2_eq_xor2U` (design document §14 item 38, D206). Without hypotheses (D70);
  listed in the historical `beyond.tsv` inventory. The original's description follows.
-/
/-
  Design document §16: the lemmas `helping_tag_start`, `helping_keys_disjoint_XX`,
  `helping_keys_disjoint_XS` and `helping_keys_disjoint_OutX` of `examples/jcs19-xor/OTYT06.spthy`
  (the journal's model of the RFID protocol OTYT06: the reader sends its next key as `kp ⊕ k1`),
  proven without hypotheses, from the origins of stored facts (`TamarinDyLean/Traces/Origin.lean`, the
  origin kit, D82) and the parities of sums (`TamarinDyLean/ProtocolProofs/XorNormal.lean`).

  Every key of a `Reader` fact is the fresh value of a step of `Setup` or `reader2`, every challenge
  of an `Initiated` fact the fresh value of a step of `reader1`, and fresh values of differently
  named rules differ. So `kp ⊕ r1` is a sum of two distinct fresh values: not a key (`XS`), equal to
  another such sum only with the same elements (`XX`: the same challenge, consumed once, so the
  same step), and not a sum `kp ⊕ k1` of a key and the next one (`OutX`). A tag's state descends
  from the one `Setup` (`helping_tag_start`).

  The aliveness proofs in `Distribution/examples/csf26_ac/jcs19_xor_UD/OTYT06/AcOTYT06Authentication.lean` assign the reader keys
  to one pad group. The public sum of two keys then hides its individual components.
-/
import Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.BeyondACXorOTYT06
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.XorNormal
import TamarinDyLean.ProtocolProofs.ACXorNormal

open DY Tamarin
open Tamarin.Notation

namespace OTYT06

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

-- origins of stored facts and their uniqueness (D82)
#tamarin_origin_kit

theorem xor2 (a b : Bytes) : xorr(a, b) = mkXorU [a, b] := app_xorU sig_multiset sig_dh sig_xor sig_ac (by decide) [a, b]

theorem rnd_atom (t : Nat) : (freshValue t 32).view? AppF = none := bytes_disjoint.app_rnd t 32

/-! ## Where keys and challenges come from -/

section Origins

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

/-- A step of `Setup` or `reader2` starts after `p`: their fresh value is a key. -/
def KeyStep (es p : List (Entry Fact Action)) : Prop :=
  (∃ σ hs, StepAt rules es p Setup σ hs) ∨ (∃ σ hs, StepAt rules es p reader2 σ hs)

omit hes in
theorem keyStep_ne {p p1 : List (Entry Fact Action)} (h : KeyStep es p) {σ1 : reader1.Vars} {hs1 : List Nat}
    (h1 : StepAt rules es p1 reader1 σ1 hs1) : freshValue (p.length + 0) 32 ≠ freshValue (p1.length + 0) 32 := by
  rcases h with ⟨σ, hs, h⟩ | ⟨σ, hs, h⟩
  · exact h.fresh_ne rule_names_nodup h1 (by decide) (by decide) (by decide)
  · exact h.fresh_ne rule_names_nodup h1 (by decide) (by decide) (by decide)

/-- The first argument of a `Reader` fact is a fresh value (of the one `Setup`). -/
theorem reader_k : ∀ u : Nat, ∀ {k kp : Bytes}, es[u]? = some (.st (.user (Fact.Reader k kp))) →
    ∃ t, k = freshValue t 32 := by
  intro u
  induction u using Nat.strongRecOn with
  | _ u ih =>
    intro k kp hu
    rcases origin_Reader hes hu with ⟨p, σ, hs, h, rfl, hk, -⟩ | ⟨p, σ, hs, h, rfl, hk, -⟩
    · exact ⟨p.length + 0, by rw [← hk]; exact freshVec_get p.length Setup.nFresh 0 (by decide)⟩
    · obtain ⟨u', hu', hst⟩ := reader2.premAt_1 h
      rw [← hk]; exact ih u' (by omega) hst

/-- The second argument of a `Reader` fact is the fresh value of a step of `Setup` or `reader2`. -/
theorem reader_kp {u : Nat} {k kp : Bytes} (hu : es[u]? = some (.st (.user (Fact.Reader k kp)))) :
    ∃ p, KeyStep es p ∧ kp = freshValue (p.length + 0) 32 := by
  rcases origin_Reader hes hu with ⟨p, σ, hs, h, -, -, hk⟩ | ⟨p, σ, hs, h, -, -, hk⟩
  · exact ⟨p, .inl ⟨σ, hs, h⟩, by rw [← hk]; exact freshVec_get p.length Setup.nFresh 0 (by decide)⟩
  · exact ⟨p, .inr ⟨σ, hs, h⟩, by rw [← hk]; exact freshVec_get p.length reader2.nFresh 0 (by decide)⟩

/-- The values of a step of `reader2`: its challenge, its keys. -/
theorem reader2_vals {p : List (Entry Fact Action)} {σ : reader2.Vars} {hs : List Nat}
    (h : StepAt rules es p reader2 σ hs) :
    (∃ p1 σ1 hs1, StepAt rules es p1 reader1 σ1 hs1 ∧ σ.r1 = freshValue (p1.length + 0) 32) ∧
    (∃ p0, KeyStep es p0 ∧ σ.kp = freshValue (p0.length + 0) 32) ∧ (∃ t, σ.k = freshValue t 32) := by
  obtain ⟨u0, -, h0⟩ := reader2.premAt_0 h
  obtain ⟨u1, -, h1⟩ := reader2.premAt_1 h
  obtain ⟨p1, σ1, hs1, hst1, -, hr⟩ := origin_Initiated hes h0
  refine ⟨⟨p1, σ1, hs1, hst1, ?_⟩, reader_kp hes h1, reader_k hes u1 h1⟩
  rw [← hr]; exact freshVec_get p1.length reader1.nFresh 0 (by decide)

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

/-- A `Tag` fact descends from the step of `Setup` that generated its first argument. -/
theorem tag_setup : ∀ u : Nat, ∀ {k x : Bytes}, es[u]? = some (.st (.user (Fact.Tag k x))) →
    ∃ p σ hs, StepAt rules es p Setup σ hs ∧ k = Setup.k (freshVec p.length Setup.nFresh) ∧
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

end Origins

/-! ## Where actions come from -/

section Actions

variable {es : List (Entry Fact Action)} (hes : ReachableE rules es)
include hes

theorem keyX_origin {i : Nat} {x : Bytes} (hd : TraceDisjoint Fact Action)
    (hi : ActionAt (build es) i (.user (Action.KeyX x))) :
    ∃ p σ hs, StepAt rules es p reader2 σ hs ∧ i = p.length + reader2.nFresh ∧ x = xorr(σ.kp, σ.r1) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Setup, reader1, tag1, reader2, tag2, desynchronized] at hact
  exact ⟨pre, σ, hs, hstep, rfl, hact⟩

theorem outK_origin {i : Nat} {x : Bytes} (hd : TraceDisjoint Fact Action)
    (hi : ActionAt (build es) i (.user (Action.OutK x))) :
    ∃ p σ hs, StepAt rules es p reader2 σ hs ∧ i = p.length + reader2.nFresh ∧
      x = xorr(reader2.k1 (freshVec p.length reader2.nFresh), σ.kp) := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Setup, reader1, tag1, reader2, tag2, desynchronized] at hact
  exact ⟨pre, σ, hs, hstep, rfl, hact⟩

/-- Every `KeyS` is a fresh value. -/
theorem keyS_atom {i : Nat} {y : Bytes} (hd : TraceDisjoint Fact Action)
    (hi : ActionAt (build es) i (.user (Action.KeyS y))) : ∃ t, y = freshValue t 32 := by
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es i _).1 hi
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Setup, reader1, tag1, reader2, tag2, desynchronized] at hact
  · exact ⟨pre.length + 0, by rw [hact]; exact freshVec_get pre.length Setup.nFresh 0 (by decide)⟩
  · obtain ⟨-, ⟨p0, -, hkp⟩, ⟨t, hk⟩⟩ := reader2_vals hes hstep
    rcases hact with rfl | rfl | rfl
    · exact ⟨t, hk⟩
    · exact ⟨pre.length + 0, freshVec_get pre.length reader2.nFresh 0 (by decide)⟩
    · exact ⟨_, hkp⟩

end Actions

/-! ## The lemmas -/

/-- **`helping_keys_disjoint_XS`**: `xorr(kp, r1)` is a sum of two fresh values, never a fresh value. -/
theorem helping_keys_disjoint_XS_proof : helping_keys_disjoint_XS := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr _ _ x y i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨p, σ, hs, h, -, rfl⟩ := keyX_origin hes hd hi
  obtain ⟨⟨p1, -, -, -, hr1⟩, ⟨p0, -, hkp⟩, -⟩ := reader2_vals hes h
  obtain ⟨t, rfl⟩ := keyS_atom hes hd hj
  rw [xor2, hr1, hkp]
  exact xor2_ne_atomU (rnd_atom _) (rnd_atom _) (rnd_atom _)

/-- **`helping_keys_disjoint_XX`**: equal sums `kp ⊕ r1` have the same challenge (a key is not a
    challenge), and the challenge's `Initiated` is consumed once. -/
theorem helping_keys_disjoint_XX_proof : helping_keys_disjoint_XX := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr hlin _ x y i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  have hl := (linear_build hd es).1 hlin
  obtain ⟨p, σ, hs, h, rfl, rfl⟩ := keyX_origin hes hd hi
  obtain ⟨p', σ', hs', h', rfl, rfl⟩ := keyX_origin hes hd hj
  obtain ⟨⟨p1, σ1, hs1, h1, hr1⟩, ⟨p0, hk0, hkp⟩, -⟩ := reader2_vals hes h
  obtain ⟨⟨p1', σ1', hs1', h1', hr1'⟩, ⟨p0', hk0', hkp'⟩, -⟩ := reader2_vals hes h'
  by_cases he : xorr(σ.kp, σ.r1) = xorr(σ'.kp, σ'.r1)
  · left
    rw [xor2, xor2, hr1, hkp, hr1', hkp'] at he
    rcases xor2_eq_xor2U (rnd_atom _) (rnd_atom _) (rnd_atom _) (rnd_atom _) (keyStep_ne hk0' h1') he with
      ⟨-, e⟩ | ⟨e, -⟩
    · have : σ.r1 = σ'.r1 := hr1.trans (e.trans hr1'.symm)
      rw [reader2_unique_r1 hes hl h h' this]
    · exact absurd e (keyStep_ne hk0 h1')
  · exact .inr he

/-- **`helping_keys_disjoint_OutX`**: `kp ⊕ k1` (a key and the step's fresh key) is never a sum
    `kp' ⊕ r1'` (a key and a challenge). -/
theorem helping_keys_disjoint_OutX_proof : helping_keys_disjoint_OutX := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr _ _ x y i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨p, σ, hs, h, -, rfl⟩ := outK_origin hes hd hi
  obtain ⟨p', σ', hs', h', -, rfl⟩ := keyX_origin hes hd hj
  obtain ⟨-, ⟨p0, hk0, hkp⟩, -⟩ := reader2_vals hes h
  obtain ⟨⟨p1', σ1', hs1', h1', hr1'⟩, ⟨p0', hk0', hkp'⟩, -⟩ := reader2_vals hes h'
  right
  intro he
  have hk1 : reader2.k1 (freshVec p.length reader2.nFresh) = freshValue (p.length + 0) 32 :=
    freshVec_get p.length reader2.nFresh 0 (by decide)
  rw [xor2, xor2, hk1, hkp, hr1', hkp'] at he
  rcases xor2_eq_xor2U (rnd_atom _) (rnd_atom _) (rnd_atom _) (rnd_atom _) (keyStep_ne hk0' h1') he with
    ⟨-, e⟩ | ⟨e, -⟩
  · exact keyStep_ne hk0 h1' e
  · exact keyStep_ne (.inr ⟨σ, hs, h⟩) h1' e

/-- **`helping_tag_start`**: a tag's state descends from the step of `Setup` that generated its
    key, which logged `Setup(k)` before. -/
theorem helping_tag_start_proof : helping_tag_start := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr _ _ x y k hk
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨ri, hri, hmem⟩ := (actionAt_build hd es k _).1 hk
  obtain ⟨pre, r, σ, hs, hstep, rfl, rfl, hact⟩ := user_action_origin hes hri hmem
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Setup, reader1, tag1, reader2, tag2, desynchronized] at hact
  obtain ⟨rfl, rfl⟩ := hact
  obtain ⟨u, hu, hst⟩ := tag1.premAt_1 hstep
  obtain ⟨p, σ0, hs0, h0, hk0, hlt⟩ := tag_setup hes u hst
  refine ⟨p.length + Setup.nFresh, (actionAt_build hd es _ _).2 ⟨_, h0.event, ?_⟩, by omega⟩
  simp [Rule.instAt, mkInstance, Setup, hk0]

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
