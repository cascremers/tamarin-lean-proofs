/-
  Design document §16 (D70, D71): `vsFromBB` and `bsFromBB` of
  `examples/thesis-LaraSchmid-evoting/chapter3_Alethea/aletheaD_vot_SmHh_functional.spthy`, without hypotheses.

  The auditor `A_1` reads the lists `<'v', v1 + v2>` and `<'b', b1 + b2>` over the authentic channel
  from `'BB'`: only the `BB` step stores `Out_A` with these tags (`Setup` only with `'spkDSG'`), and it
  logs `BB_tal` and `BB_rec` of the same lists, earlier than the auditor's step (the stored facts sit
  between the two steps). No normal form is needed: the lists are the same values.
-/
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_SmHh_functional.ThAletheaDVotSmHhF
import Distribution.examples.thesis_LaraSchmid_evoting.chapter3_Alethea.aletheaD_vot_SmHh_functional.ThAletheaDVotSmHhFProofs

open DY Tamarin
open Tamarin.Notation

namespace aletheaD_vot_SmHh_functional

section

variable {es : List (Entry Fact Action)}

/-- `In_A(X, m)` was stored after an `Out_A(X, m)`. -/
theorem inA_outA_lt (hes : ReachableE rules es) {t : Nat} {X m : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.In_A X m)))) :
    ∃ t' : Nat, t' < t ∧ es[t']? = some (.st (.user (Fact.Out_A X m))) := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, BB, A_1, H_3] at hm; done)
  simp only [ChanIn_A, List.length_cons, List.length_nil] at hc hf
  match c, hc with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Fact.In_A.injEq] at hf
    obtain ⟨t1, ht1lt, ht1⟩ := prem_get hstep 0 (by simp [ChanIn_A])
    simp only [ChanIn_A, List.getElem_cons_zero, Prem.fact] at ht1
    rw [hf.1, hf.2] at ht1
    obtain ⟨pre', r', σ', hs', c', hc', hstep', hf', rfl⟩ := fact_origin hes ht1
    have hm' : _ ∈ _ := List.getElem_mem hc'
    rw [hf'] at hm'
    rcases mem_rules hstep'.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, BB, A_1, H_3] at hm'; done)
    simp only [ChanOut_A, List.length_cons, List.length_nil] at hc' hf'
    match c', hc' with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Fact.Auth.injEq] at hf'
      obtain ⟨t2, ht2lt, ht2⟩ := prem_get hstep' 0 (by simp [ChanOut_A])
      simp only [ChanOut_A, List.getElem_cons_zero, Prem.fact] at ht2
      rw [hf'.1, hf'.2] at ht2
      exact ⟨t2, by omega, ht2⟩

/-- A stored `Out_A(X, <tag, u>)` with a tag other than `'spkDSG'`: a conclusion of an earlier `BB` step. -/
theorem outA_bb_lt (hes : ReachableE rules es) {t : Nat} {X : Bytes} {tag : String} {u : Bytes}
    (ht : es[t]? = some (.st (.user (Fact.Out_A X ⟪pub tag, u⟫)))) (htag : tag ≠ "spkDSG") :
    ∃ (pre : List (Entry Fact Action)) (σ : BB.Vars) (hs : List Nat) (k : Nat) (hk : k < 4),
      StepAt rules es pre BB σ hs ∧
      Fact.Out_A X ⟪pub tag, u⟫ = (BB.concs σ (freshVec pre.length BB.nFresh))[k]'(by simp [BB]; omega) ∧
      pre.length + BB.nFresh < t := by
  obtain ⟨pre, r, σ, hs, c, hc, hstep, hf, rfl⟩ := fact_origin hes ht
  have hm : _ ∈ _ := List.getElem_mem hc
  rw [hf] at hm
  rcases mem_rules hstep.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, BB, A_1, H_3] at hm; done)
  · simp only [Setup, List.mem_cons, List.not_mem_nil, or_false, Fact.Out_A.injEq, reduceCtorEq, false_or] at hm
    exact absurd (tag_eq hm.2).1 htag
  · exact ⟨pre, σ, hs, c, by simpa [BB] using hc, hstep, hf.symm, by omega⟩

end

theorem vsFromBB_proof : vsFromBB := by
  rintro tr h - - A x1 - x2 - i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes hi
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, BB, A_1, H_3] at hm; done)
  simp only [A_1, List.mem_cons, List.not_mem_nil, or_false, Action.Learn_A_Vs.injEq, reduceCtorEq, false_or] at hm
  obtain ⟨t, htlt, ht⟩ := prem_get hst 3 (by simp [A_1])
  simp only [A_1, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨t', ht'lt, ht'⟩ := inA_outA_lt hes ht
  obtain ⟨pb, σb, hsb, k, hk, hb, hf, hlt⟩ := outA_bb_lt hes ht' (by decide)
  match k, hk with
  | 2, _ =>
    simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
    refine ⟨σb.BB, pb.length + BB.nFresh, ?_, by omega⟩
    rw [(tag_eq hm.2).2, (tag_eq hf.2).2]
    exact act_of_step hb (by simp [BB])
  | 0, _ | 1, _ | 3, _ =>
    simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
    exact absurd (tag_eq hf.2).1 (by decide)

theorem bsFromBB_proof : bsFromBB := by
  rintro tr h - - A x1 - x2 - i hi
  obtain ⟨es, rfl, hes⟩ := build_of_reachable trace_disjoint h
  obtain ⟨pre, r, σ, hs, hst, rfl, hm⟩ := step_of hes hi
  rcases mem_rules hst.mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (simp [ChanOut_S, ChanIn_S, ChanOut_A, ChanIn_A, publickeyinfrastructure, Setup, H_1, D_1, H_2, BB, A_1, H_3] at hm; done)
  simp only [A_1, List.mem_cons, List.not_mem_nil, or_false, Action.Learn_A_Bs.injEq, reduceCtorEq, false_or] at hm
  obtain ⟨t, htlt, ht⟩ := prem_get hst 1 (by simp [A_1])
  simp only [A_1, List.getElem_cons_succ, List.getElem_cons_zero, Prem.fact] at ht
  obtain ⟨t', ht'lt, ht'⟩ := inA_outA_lt hes ht
  obtain ⟨pb, σb, hsb, k, hk, hb, hf, hlt⟩ := outA_bb_lt hes ht' (by decide)
  match k, hk with
  | 0, _ =>
    simp only [BB, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
    refine ⟨σb.BB, pb.length + BB.nFresh, ?_, by omega⟩
    rw [(tag_eq hm.2).2, (tag_eq hf.2).2]
    exact act_of_step hb (by simp [BB])
  | 1, _ | 2, _ | 3, _ =>
    simp only [BB, List.getElem_cons_succ, List.getElem_cons_zero, Fact.Out_A.injEq] at hf
    exact absurd (tag_eq hf.2).1 (by decide)

end aletheaD_vot_SmHh_functional
