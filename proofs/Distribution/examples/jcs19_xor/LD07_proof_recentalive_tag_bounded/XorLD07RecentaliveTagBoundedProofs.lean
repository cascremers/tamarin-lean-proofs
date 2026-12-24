/-
  Design document §16: the lemmas `helping_keys_disjoint_XS` and `helping_tag_start` of
  `examples/jcs19-xor/LD07_proof-recentalive-tag-bounded.spthy` (the RFID protocol LD07 of the journal: the reader sends its next
  key as `kp ⊕ k1`), proven without hypotheses, from the origins of stored facts
  (`TamarinDyLean/Traces/Origin.lean`, the origin kit, D82) and the parities of sums
  (`TamarinDyLean/ProtocolProofs/XorNormal.lean`).
  This copy is Tamarin's output with a proof (a printed copy: `h` is a user function there).

  Every key of a `Reader` fact and every challenge of an `Initiated` fact is a fresh value, so
  `kp ⊕ r1` is a sum of two atoms, never a key (`XS`); a tag's state descends from the one
  `Setup`, which logged `Setup(k)` before (`helping_tag_start`).
-/
import Distribution.examples.jcs19_xor.LD07_proof_recentalive_tag_bounded.XorLD07RecentaliveTagBounded
import TamarinDyLean.Traces.Origin
import TamarinDyLean.ProtocolProofs.XorNormal

open DY Tamarin
open Tamarin.Notation

namespace LD07_proof_recentalive_tag_bounded

-- `bytes_disjoint` and `trace_disjoint`, proven for this theory (design document §17, D70)
#tamarin_disjointness

-- origins of stored facts and their uniqueness (D82)
#tamarin_origin_kit

theorem xor2 (a b : Bytes) : xor(a, b) = mkXor [a, b] := app_xor sig_xor [a, b]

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
    ∃ p σ hs, StepAt rules es p reader2 σ hs ∧ x = xor(σ.kp, σ.r1) := by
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

/-- **`helping_keys_disjoint_XS`**: `kp ⊕ r1` is a sum of two fresh values, never a fresh value. -/
theorem helping_keys_disjoint_XS_proof : helping_keys_disjoint_XS := by
  have hd : TraceDisjoint Fact Action := trace_disjoint
  intro tr hr _ _ x y i j ⟨hi, hj⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable hd hr
  obtain ⟨p, σ, hs, h, rfl⟩ := keyX_origin hes hd hi
  obtain ⟨⟨t1, hr1⟩, -, ⟨t2, hkp⟩⟩ := reader2_fresh hes h
  obtain ⟨t, rfl⟩ := keyS_fresh hes hd hj
  rw [xor2, hr1, hkp]
  exact xor2_ne_atom (rnd_atom _) (rnd_atom _) (rnd_atom _)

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

end LD07_proof_recentalive_tag_bounded
