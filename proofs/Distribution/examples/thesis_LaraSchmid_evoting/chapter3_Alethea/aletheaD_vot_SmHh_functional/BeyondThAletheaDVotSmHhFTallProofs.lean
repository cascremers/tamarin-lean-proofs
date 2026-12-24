/-
  Beyond Tamarin (improvement item 20, D267): `Tall_As_Rec_D_1…8` of
  `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/aletheaD_vot_SmHh_functional.spthy` (the copy of
  `aletheaD_vot_SmHh` that Tamarin printed: functions instead of builtins), on which Tamarin times out
  within the corpus's limits (`results/replay.tsv` status `tamarin-timeout`; it verifies them for
  `aletheaD_vot_SmHh`). `ThAletheaDVotSmHhFProofs` ported the original's proof file for `indivVerif_b`
  and `indivVerif_v` and left these out; here they are, from `ThAletheaDVotSmHhProofs` with the premise and conclusion nested to the left as printed, on the
  helpers of `ThAletheaDVotSmHhFProofs` (`core_T`). Without hypotheses (D70); listed in
  the historical `beyond.tsv` inventory.
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_SmHh_functional.ThAletheaDVotSmHhF
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_SmHh_functional.ThAletheaDVotSmHhFProofs

open DY Tamarin
open Tamarin.Notation

namespace aletheaD_vot_SmHh_functional

theorem Tall_As_Rec_D_1_proof : Tall_As_Rec_D_1 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, -⟩, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  refine ⟨b, BB, _, ?_, _, ?_, _, ?_, _, ?_, da, hnda, db, hndb, b2, ⟨⟨⟨⟨hrec, htal⟩, hpsk⟩, hspk⟩, ?_⟩, hballots⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])

theorem Tall_As_Rec_D_2_proof : Tall_As_Rec_D_2 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, -⟩, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  refine ⟨b, BB, _, ?_, _, ?_, _, ?_, _, ?_, da, hnda, db, hndb, b2, ⟨⟨⟨⟨hrec, htal⟩, hpsk⟩, hspk⟩, ?_⟩, hballots⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])

theorem Tall_As_Rec_D_3_proof : Tall_As_Rec_D_3 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, -⟩, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  refine ⟨b, BB, _, ?_, _, ?_, _, ?_, _, ?_, da, hnda, db, hndb, b2, ⟨⟨⟨⟨hrec, htal⟩, hpsk⟩, hspk⟩, ?_⟩, hballots⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])

theorem Tall_As_Rec_D_4_proof : Tall_As_Rec_D_4 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, -⟩, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  refine ⟨b, BB, _, ?_, _, ?_, _, ?_, _, ?_, da, hnda, db, hndb, b2, ⟨⟨⟨⟨hrec, htal⟩, hpsk⟩, hspk⟩, ?_⟩, hballots⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])

theorem Tall_As_Rec_D_5_proof : Tall_As_Rec_D_5 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, -⟩, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  refine ⟨b, BB, _, ?_, _, ?_, _, ?_, _, ?_, da, hnda, db, hndb, b2, ⟨⟨⟨⟨hrec, htal⟩, hpsk⟩, hspk⟩, ?_⟩, hballots⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])

theorem Tall_As_Rec_D_6_proof : Tall_As_Rec_D_6 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, -⟩, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  refine ⟨b, BB, _, ?_, _, ?_, _, ?_, _, ?_, da, hnda, db, hndb, b2, ⟨⟨⟨⟨hrec, htal⟩, hpsk⟩, hspk⟩, ?_⟩, hballots⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])

theorem Tall_As_Rec_D_7_proof : Tall_As_Rec_D_7 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, -⟩, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  refine ⟨b, BB, _, ?_, _, ?_, _, ?_, _, ?_, da, hnda, db, hndb, b2, ⟨⟨⟨⟨hrec, htal⟩, hpsk⟩, hspk⟩, ?_⟩, hballots⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])

theorem Tall_As_Rec_D_8_proof : Tall_As_Rec_D_8 := by
  rintro tr h hlin ⟨hos, -⟩ A a spkDSG p votes ballots bPrimes sk - xa ra xb rb ⟨⟨⟨⟨⟨h1, -⟩, h3⟩, h4⟩, -⟩, h6⟩
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  have hl := (linear_build trace_disjoint es).1 hlin
  obtain ⟨b, b2, BB, P, pa, pb, va, vb, da, db, K, hrec, htal, hpsk, hspk, hvotes, hballots, hZ, hnva, hnvb, hnda,
    hndb, hra, hrb⟩ := core_T hes hl hos h1 h3 h4 h6
  obtain ⟨-, hpab, hvab, -⟩ := verzkp_inj hZ
  obtain ⟨rfl, rfl⟩ := tuple2_inj hpab
  obtain ⟨rfl, rfl⟩ := tuple2_inj hvab
  refine ⟨b, BB, _, ?_, _, ?_, _, ?_, _, ?_, da, hnda, db, hndb, b2, ⟨⟨⟨⟨hrec, htal⟩, hpsk⟩, hspk⟩, ?_⟩, hballots⟩
  all_goals first
    | exact hnva | exact hnvb | exact hra _ _ _ rfl | exact hrb _ _ _ rfl | exact hvotes
    | (rw [hvotes, app_union, app_union, mkUnion_comm])


end aletheaD_vot_SmHh_functional
