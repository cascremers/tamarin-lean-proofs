import Distribution.examples.sapic.export.States.scytl_voting_system.ScytlChecks

namespace Scytl_Voting_System.Safety.Check
open Tamarin.Semantics
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000

theorem unarySafe {ctx : Context} (f : FunctionSymbolName) {x : M}
    (a : Safe ctx x) (fallback : Safe ctx (.app f [x])) : Safe ctx (reduce f [x]) :=
  destruct (by intro y hy; obtain rfl := List.mem_singleton.mp hy; exact a) fallback

theorem binarySafe {ctx : Context} (f : FunctionSymbolName) {x y : M}
    (a : Safe ctx x) (b : Safe ctx y) (fallback : Safe ctx (.app f [x,y])) :
    Safe ctx (reduce f [x,y]) := by
  refine destruct ?_ fallback
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact a
  · obtain rfl := List.mem_singleton.mp hz
    exact b

theorem deduction (ctx : Context) {r : Rule}
    (hr : r ∈ [Rules[85], Rules[86], Rules[87], Rules[88], Rules[89], Rules[90], Rules[91], Rules[92], Rules[93], Rules[94], Rules[95], Rules[96], Rules[97], Rules[98], Rules[99], Rules[100], Rules[101], Rules[102], Rules[103], Rules[104], Rules[105], Rules[106], Rules[107], Rules[108], Rules[109], Rules[110], Rules[111], Rules[112], Rules[113], Rules[114], Rules[115], Rules[116], freshRule]) :
    Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact a
  · have a := (pre _ (.head _))
    exact a
  · exact atomSafe (pre _ (.head _))
  · obtain ⟨p,hp⟩ := f.sorted ⟨"x",.pub⟩
    change Safe ctx (norm (σ ⟨"x",.pub⟩))
    rw [hp]
    exact True.intro
  · exact ⟨(pre _ (.head _)),(pre _ (.tail _ (.head _)))⟩
  · exact binarySafe "check" (x := X σ "x1") (y := X σ "x2") (pre _ (.head _)) (pre _ (.tail _ (.head _))) True.intro
  · exact binarySafe "dec" (x := X σ "x1") (y := X σ "x2") (pre _ (.head _)) (pre _ (.tail _ (.head _))) True.intro
  · have a := (pre _ (.tail _ (.head _)))
    exact a
  · exact publicCode (k := X σ "x1") (pre _ (.head _)) (X σ "x2")
  · exact unarySafe "get_id" (x := X σ "x1") (pre _ (.head _)) True.intro
  · exact unarySafe "get_message" (x := X σ "x1") (pre _ (.head _)) True.intro
  · exact binarySafe "get_w" (x := X σ "x1") (y := X σ "x2") (pre _ (.head _)) (pre _ (.tail _ (.head _))) True.intro
  · have a := (pre _ (.head _))
    exact a
  · exact published (k := X σ "x1") (pre _ (.head _))
  · have a := (pre _ (.tail _ (.head _)))
    exact a
  · have a := (pre _ (.tail _ (.head _)))
    exact a
  · have a := (pre _ (.head _))
    exact a.1
  · have a := (pre _ (.head _))
    exact a.2
  · have a := (pre _ (.head _))
    exact a.1
  · have a := (pre _ (.head _))
    exact a.2
  · obtain ⟨n,h⟩ := f.sorted ⟨"x",.fresh⟩
    change Atom (norm (σ ⟨"x",.fresh⟩))
    rw [h]
    exact ⟨n,rfl⟩


theorem preserves (ctx : Context) {r : Rule} (hr : r ∈ Rules ++ [freshRule]) : Preserves ctx r := by
  change r ∈ ([Rules[0], Rules[1], Rules[2], Rules[3], Rules[4], Rules[5], Rules[6], Rules[7], Rules[8], Rules[9], Rules[10], Rules[11], Rules[12], Rules[13], Rules[14], Rules[15], Rules[16]] ++
    [Rules[17], Rules[18], Rules[19], Rules[20], Rules[21], Rules[22], Rules[23], Rules[24], Rules[25], Rules[26], Rules[27], Rules[28], Rules[29], Rules[30], Rules[31], Rules[32], Rules[33], Rules[34], Rules[35], Rules[36], Rules[37], Rules[38]] ++
    [Rules[39], Rules[40], Rules[41], Rules[42], Rules[43], Rules[44], Rules[45], Rules[46], Rules[47], Rules[48], Rules[49], Rules[50], Rules[51], Rules[52], Rules[53], Rules[54]] ++
    [Rules[55], Rules[56], Rules[57], Rules[58], Rules[59], Rules[60], Rules[61], Rules[62], Rules[63], Rules[64], Rules[65], Rules[66], Rules[67], Rules[68], Rules[69], Rules[70], Rules[71], Rules[72], Rules[73], Rules[74], Rules[75], Rules[76], Rules[77], Rules[78], Rules[79], Rules[80], Rules[81], Rules[82], Rules[83], Rules[84]] ++
    [Rules[85], Rules[86], Rules[87], Rules[88], Rules[89], Rules[90], Rules[91], Rules[92], Rules[93], Rules[94], Rules[95], Rules[96], Rules[97], Rules[98], Rules[99], Rules[100], Rules[101], Rules[102], Rules[103], Rules[104], Rules[105], Rules[106], Rules[107], Rules[108], Rules[109], Rules[110], Rules[111], Rules[112], Rules[113], Rules[114], Rules[115], Rules[116], freshRule]) at hr
  simp only [List.mem_append] at hr
  rcases hr with (((a | a) | a) | a) | a
  · exact initialization ctx a
  · exact voting ctx a
  · exact registration ctx a
  · exact server ctx a
  · exact deduction ctx a

theorem invariant (ctx : Context) {f t} (seen : ctx.ex.trace.actionOccursAt f t) :
    HoldsAt ctx f :=
  Execution.valid_action_invariant (T := deep) ctx.valid (HoldsAt ctx)
    (fun fire hr => preserves ctx hr fire) seen

end Scytl_Voting_System.Safety.Check
