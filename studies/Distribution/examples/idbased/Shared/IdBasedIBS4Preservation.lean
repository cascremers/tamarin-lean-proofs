import Distribution.examples.idbased.Shared.IdBasedIBS4Invariant

namespace BP_IBS_4.Signature
open Tamarin.Semantics Exposure
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
noncomputable section

theorem privateSafe (w : Target) (x k : M) (h : Safe w (cls k)) :
    Safe w (cls (.app "IBPriv" [x,k])) := by
  classical
  apply (flagSafe _).mpr
  change (_ && (bits w (cls k)).1 []) = false
  rw [h]; exact Bool.and_false _

theorem signedSafe (w : Target) (x k : M) (h : Safe w (cls k)) :
    Safe w (cls (.app "idsign" [x,k])) := by
  classical
  apply (flagSafe _).mpr
  change (_ && (bits w (cls k)).1 []) = false
  rw [h]; exact Bool.and_false _

theorem honestSignature {c : Context} {id : C} {msg key : M}
    (sk : (bits c.w (cls key)).1 = flag (idFlag id c.id)) (notIssued : id = c.id → cls msg ≠ c.msg) :
    Safe c.w (cls (.app "idsign" [msg,key])) := by
  classical
  apply (flagSafe _).mpr
  change (decide (((model c.w).eval msg).1 = c.msg) && (bits c.w (cls key)).1 []) = false
  rw [sk,payload]
  by_cases eq : id = c.id
  · simp [notIssued eq]
  · simp [idFlag,eq,flag]

theorem deduce {c : Context} {r : Rule} (hr : r ∈ R.drop 10 ++ [freshRule]) : Preserves c r := by
  classical
  intro i σ fire pre p hm
  change r ∈ [R[10],R[11],R[12],R[13],R[14],R[15],R[16],R[17],R[18],R[19],R[20],
    R[21],R[22],R[23],R[24],R[25],R[26],R[27],R[28],R[29],R[30],freshRule] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 := pre R[10].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    all_goals exact h0
  · have h0 := pre R[11].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    all_goals exact h0
  · have h0 := pre R[12].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    have tagged := freshBits c.valid fire "x" c.id c.msg (.head _)
    change (bits c.w (cls (F σ "x"))).1 = clear
    rw [tagged]
    exact (flagSafe _).mpr (@decide_eq_false _ (Classical.propDecidable _) (fun h => List.not_mem_nil h))
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    obtain ⟨_,hp⟩ := fire.sorted ⟨"x",.pub⟩
    change Safe c.w (cls (P σ "x"))
    unfold P
    rw [hp]
    rfl
  · have h0 := pre R[14].premises[0] (.head _)
    have h1 := pre R[14].premises[1] (.tail _ (.head _))
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact (normalPair c.w _ _).mpr ⟨h0,h1⟩
  · have h0 := pre R[15].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact funext fun p => congrFun h0 (false :: p)
  · have h0 := pre R[16].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact funext fun p => congrFun h0 (true :: p)
  · have h0 := pre R[17].premises[0] (.head _)
    have h1 := pre R[17].premises[1] (.tail _ (.head _))
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    all_goals exact h0
  · have h0 := pre R[18].premises[0] (.head _)
    have h1 := pre R[18].premises[1] (.tail _ (.head _))
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    change Safe c.w (cls (V σ "x1")) at h0
    change Safe c.w (cls (V σ "x2")) at h1
    exact funext fun p => show ((bits c.w (cls (V σ "x1"))).1 p ^^
        (bits c.w (cls (V σ "x2"))).1 p) = false by rw [h0,h1]; rfl
  · have h0 := pre R[19].premises[0] (.head _)
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    all_goals exact h0
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    rfl
  · repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    rfl
  · have h0 := pre R[22].premises[0] (.head _)
    have h1 := pre R[22].premises[1] (.tail _ (.head _))
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    exact h1
  · have h0 := pre R[23].premises[0] (.head _)
    have h1 := pre R[23].premises[1] (.tail _ (.head _))
    repeat' first
      | exact (List.not_mem_nil hm).elim
      | obtain rfl | hm := List.mem_cons.mp hm
      | exact True.intro
    rfl
  all_goals repeat' first
    | exact (List.not_mem_nil hm).elim
    | obtain rfl | hm := List.mem_cons.mp hm
    | exact True.intro
  all_goals first
    | rfl
    | exact signedSafe c.w _ _ (pre _ (.tail _ (.head _)))
    | exact privateSafe c.w _ _ (pre _ (.tail _ (.head _)))

end
end BP_IBS_4.Signature
