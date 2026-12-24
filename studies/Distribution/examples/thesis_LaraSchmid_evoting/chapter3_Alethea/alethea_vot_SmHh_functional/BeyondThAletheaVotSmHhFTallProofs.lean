/-
  Beyond Tamarin (improvement item 20, D267): `TalliedAsRec_1…8` of
  `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/alethea_vot_SmHh_functional.spthy`, on which
  Tamarin times out within the corpus's limits (`results/replay.tsv` status `tamarin-timeout`).
  `ThAletheaVotSmHhFProofs` proves `indivVerif1` and `indivVerif2` and left these out. The proof is
  that of `Tall_As_Rec_1…8` in `ThAletheaVotSmHhProofs`, on the helpers of `ThAletheaVotSmHhFProofs`
  (`core_T`), with the premise and conclusion nested to the left as printed. The statement adds
  `not(sskD1 = sskD2)`: the auditor's keys `sskDa`, `sskDb` are those of `Setup`'s `BB_pskDs`, the
  hashes `h(<'H1', ~x1>)` and `h(<'H2', ~x2>)`, which differ (`keys_ne`). Without hypotheses (D70);
  listed in the historical `beyond.tsv` inventory.
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh_functional.ThAletheaVotSmHhF
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.alethea_vot_SmHh_functional.ThAletheaVotSmHhFProofs

open DY Tamarin
open Tamarin.Notation

namespace alethea_vot_SmHh_functional

theorem pk_args (x : Bytes) : unionArgs pk(x) = [pk(x)] := by
  rw [free_node "pk" (by decide)]; exact unionArgs_node (by decide)

theorem pk_normal {x : Bytes} (hx : IsNormal sig x) : IsNormal sig pk(x) :=
  .app "pk" [x] (by simp only [List.length_cons, List.length_nil]; decide) (by simp [hx])

theorem pk_inj {a b : Bytes} (h : pk(a) = pk(b)) : a = b := by
  rw [free_node "pk" (by decide), free_node "pk" (by decide)] at h; simpa using (node_inj h).2

theorem h_inj {a b : Bytes} (h : h(a) = h(b)) : a = b := by
  rw [free_node "h" (by decide), free_node "h" (by decide)] at h; simpa using (node_inj h).2

section

variable {es : List (Entry Fact Action)}

/-- `BB_pskDs(X, <'spkDSG', u>)`: `Setup`'s, with the hashes of the two voters' secrets. -/
theorem pskDs_setup (hes : ReachableE rules es) {b2 : Nat} {X u : Bytes}
    (hb2 : ActionAt (build es) b2 (LAction.user (Action.BB_pskDs X ⟪pub "spkDSG", u⟫))) :
    ∃ x1 x2, u = union(pk(h(⟪pub "H1", x1⟫)), pk(h(⟪pub "H2", x2⟫))) := by
  obtain ⟨pre, r, σ, hs, hst, -, hm⟩ := step_of hes hb2
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, BB, A_1, H_3] at hm; done)
  simp only [Setup, List.mem_cons, List.not_mem_nil, or_false, Action.BB_pskDs.injEq, reduceCtorEq, false_or] at hm
  exact ⟨_, _, (tag_eq hm.2).2⟩

/-- The auditor's two keys differ: they are those of `Setup`. -/
theorem keys_ne (hes : ReachableE rules es) {b2 : Nat} {X da db : Bytes} (hda : IsNormal sig da)
    (hb2 : ActionAt (build es) b2 (LAction.user (Action.BB_pskDs X ⟪pub "spkDSG", union(pk(da), pk(db))⟫))) :
    da ≠ db := by
  rintro rfl
  obtain ⟨x1, x2, hu⟩ := pskDs_setup hes hb2
  rw [app_union, app_union] at hu
  rcases union2_eq (ugood (pk_normal hda)) (ugood (pk_normal hda)) (pk_args _) (pk_args _) hu with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · have := (tag_eq (h_inj (pk_inj (h1.symm.trans h2)))).1
    exact absurd this (by decide)

end

theorem TalliedAsRec_1_proof : TalliedAsRec_1 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, -⟩, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  rw [hspk] at hpsk
  refine ⟨b, BB, xa, ?_, xb, ?_, ra, ?_, rb, ?_, da, hnda, db, hndb, b2, ⟨⟨⟨⟨hrec, htal⟩, hpsk⟩, ?_⟩, hballots⟩,
    keys_ne hes hnda hpsk⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])

theorem TalliedAsRec_2_proof : TalliedAsRec_2 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, -⟩, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  rw [hspk] at hpsk
  refine ⟨b, BB, xa, ?_, xb, ?_, ra, ?_, rb, ?_, da, hnda, db, hndb, b2, ⟨⟨⟨⟨hrec, htal⟩, hpsk⟩, ?_⟩, hballots⟩,
    keys_ne hes hnda hpsk⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])

theorem TalliedAsRec_3_proof : TalliedAsRec_3 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, -⟩, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  rw [hspk] at hpsk
  refine ⟨b, BB, xb, ?_, xa, ?_, rb, ?_, ra, ?_, da, hnda, db, hndb, b2, ⟨⟨⟨⟨hrec, htal⟩, hpsk⟩, ?_⟩, hballots⟩,
    keys_ne hes hnda hpsk⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])

theorem TalliedAsRec_4_proof : TalliedAsRec_4 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, -⟩, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  rw [hspk] at hpsk
  refine ⟨b, BB, xb, ?_, xa, ?_, rb, ?_, ra, ?_, da, hnda, db, hndb, b2, ⟨⟨⟨⟨hrec, htal⟩, hpsk⟩, ?_⟩, hballots⟩,
    keys_ne hes hnda hpsk⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])

theorem TalliedAsRec_5_proof : TalliedAsRec_5 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, -⟩, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  rw [hspk] at hpsk
  refine ⟨b, BB, xa, ?_, xb, ?_, ra, ?_, rb, ?_, da, hnda, db, hndb, b2, ⟨⟨⟨⟨hrec, htal⟩, hpsk⟩, ?_⟩, hballots⟩,
    keys_ne hes hnda hpsk⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])

theorem TalliedAsRec_6_proof : TalliedAsRec_6 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, -⟩, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  rw [hspk] at hpsk
  refine ⟨b, BB, xa, ?_, xb, ?_, ra, ?_, rb, ?_, da, hnda, db, hndb, b2, ⟨⟨⟨⟨hrec, htal⟩, hpsk⟩, ?_⟩, hballots⟩,
    keys_ne hes hnda hpsk⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])

theorem TalliedAsRec_7_proof : TalliedAsRec_7 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, -⟩, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  rw [hspk] at hpsk
  refine ⟨b, BB, xb, ?_, xa, ?_, rb, ?_, ra, ?_, da, hnda, db, hndb, b2, ⟨⟨⟨⟨hrec, htal⟩, hpsk⟩, ?_⟩, hballots⟩,
    keys_ne hes hnda hpsk⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])

theorem TalliedAsRec_8_proof : TalliedAsRec_8 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, -⟩, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  rw [hspk] at hpsk
  refine ⟨b, BB, xb, ?_, xa, ?_, rb, ?_, ra, ?_, da, hnda, db, hndb, b2, ⟨⟨⟨⟨hrec, htal⟩, hpsk⟩, ?_⟩, hballots⟩,
    keys_ne hes hnda hpsk⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])


end alethea_vot_SmHh_functional
