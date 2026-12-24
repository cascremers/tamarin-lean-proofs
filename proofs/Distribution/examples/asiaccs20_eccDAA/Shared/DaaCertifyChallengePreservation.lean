import Distribution.examples.asiaccs20_eccDAA.Shared.DaaCertifyChallengeOrigin

namespace TPM_DAA_JoinCertify_with_fix_noBSN.JoinSecurity
open Tamarin.Semantics Unforgeable
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

private theorem setup (H : Context) {r : Rule} (hr : r ∈ [R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7], R[8], R[9], R[10], R[11], R[12], R[13]]) : ChallengeStep H r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
    | rfl
  all_goals try (apply differentReply; first | (intro bad; exact absurd (congrArg (fun m => match m with | .pub _ => true | _ => false) bad) (by decide)) | exact of_decide_eq_true rfl)
  all_goals try ((repeat' first | exact True.intro | apply And.intro) <;> done)
  · exact pre R[0].premises[0] (.head _)
  · exact pre R[1].premises[0] (.head _)
  · exact ⟨challengeFresh (ctx := H) f "x" (.head _) (by decide +kernel),challengeFresh (ctx := H) f "y" (.tail _ (.head _)) (by decide +kernel)⟩
  · have other := pre _ (.head _)
    exact ⟨other.1,other.2⟩
  · exact pre R[5].premises[0] (.head _)
  · exact ddaUnrevealed (ctx := H) f
  · exact ⟨trivial,⟨⟨trivial,constant H "P1"⟩,trivial⟩⟩

private theorem joinSteps (H : Context) {r : Rule} (hr : r ∈ [R[14], R[15], R[16], R[17], R[18], R[19], R[20], R[21], R[22], R[23], R[24], R[25], R[26], R[27], R[28]]) : ChallengeStep H r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
    | rfl
  all_goals try (apply differentReply; first | (intro bad; exact absurd (congrArg (fun m => match m with | .pub _ => true | _ => false) bad) (by decide)) | exact of_decide_eq_true rfl)
  all_goals try ((repeat' first | exact True.intro | apply And.intro) <;> done)
  · exact ⟨trivial,trivial,⟨trivial,trivial⟩,⟨trivial,challengeFresh (ctx := H) f "s" (.tail _ (.tail _ (.head _))) (by decide +kernel)⟩,trivial⟩
  · exact ⟨trivial,trivial,trivial,challengeAtExport (ctx := H) f,trivial⟩
  · exact ⟨trivial,⟨trivial,⟨trivial,⟨challengeFresh (ctx := H) f "s_2" (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (by decide +kernel),⟨⟨constant H "P1",⟨other H "multp" _,⟨fun eq => (other H "multp" _ eq).elim,⟨other H "multp" _,⟨trivial,fun eq => (other H "H_n_8" _ eq).elim⟩⟩⟩⟩⟩,trivial⟩⟩⟩⟩⟩
  · exact (pre _ (.head _)).2.2.2.2.1
  · have z := pre _ (.tail _ (.tail _ (.head _)))
    exact ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1⟩
  · exact pre R[28].premises[0] (.head _)

private theorem certificateSteps (H : Context) {r : Rule} (hr : r ∈ [R[29], R[30], R[31], R[32], R[33], R[34], R[35], R[36], R[37], R[38]]) : ChallengeStep H r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
    | rfl
  all_goals try (apply differentReply; first | (intro bad; exact absurd (congrArg (fun m => match m with | .pub _ => true | _ => false) bad) (by decide)) | exact of_decide_eq_true rfl)
  all_goals try ((repeat' first | exact True.intro | apply And.intro) <;> done)
  all_goals first
    | exact pre R[30].premises[0] (.head _)
    | exact pre R[32].premises[1] (.tail _ (.head _))
    | exact pre R[34].premises[0] (.head _)
    | exact pre R[35].premises[1] (.tail _ (.head _))
    | exact challengeFresh (ctx := H) f "g" (.tail _ (.head _)) (by decide +kernel)
    | exact ⟨other H "multp" _,other H "multp" _,other H "plus" _,other H "multp" _⟩
    | exact ⟨trivial,other H "multp" _,other H "multp" _,other H "plus" _,other H "multp" _⟩
    | (intro a b s n eq
       have same := congrArg (fun m => atArg 0 (atArg 1 (atArg 1 m))) eq
       change _ = s at same
       rw [← same]
       exact certResponse H _ _ _ _)
    | (have reply := pre _ (.head _)
       have data := pre _ (.tail _ (.head _))
       exact ⟨trivial,trivial,trivial,data.1,data.2.1,data.2.2.1,data.2.2.2,trivial,reply _ _ _ _ rfl,trivial⟩)

private theorem operations (H : Context) {r : Rule}
    (hr : r ∈ [R[39], R[40], R[41], R[42], R[43], R[44], R[45], R[46], R[47], R[48], R[49], R[50]]) :
    ChallengeStep H r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact challengeFresh (ctx := H) f "x" (.head _) (by decide +kernel)
  · obtain ⟨p,hp⟩ := f.sorted ⟨"x",.pub⟩
    change ChallengeSafe H (norm (Pub σ "x"))
    unfold Pub
    rw [hp]
    exact True.intro
  · exact ⟨(pre _ (.head _)),(pre _ (.tail _ (.head _)))⟩
  · exact challengeFirst (ctx := H) (x := X σ "x1") (pre _ (.head _))
  · exact challengeLast (ctx := H) (x := X σ "x1") (pre _ (.head _))
  · have a := (pre _ (.head _))
    exact a
  · exact challengeAdec (ctx := H) (x := X σ "x1") (pre _ (.head _)) (X σ "x2")
  · have a := (pre _ (.head _))
    exact a
  · exact challengeSdec (ctx := H) (x := X σ "x1") (pre _ (.head _)) (X σ "x2")

private theorem functions (H : Context) {r : Rule}
    (hr : r ∈ [R[51], R[52], R[53], R[54], R[55], R[56], R[57], R[58], R[59], R[60], R[61], R[62], R[63], R[64], R[65], R[66], R[67], R[68], R[69], R[70], R[71], R[72], R[73], R[74], R[75], R[76], R[77], R[78], R[79], R[80], R[81], R[82], R[83], R[84], R[85], R[86], R[87], R[88], R[89], R[90], R[91], R[92], R[93], R[94], R[95], R[96], R[97], R[98], freshRule]) :
    ChallengeStep H r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  · exact challengeMul (ctx := H) (X σ "x1") (pre _ (.tail _ (.head _)))
  · exact challengePlus (ctx := H) (X σ "x1") (pre _ (.tail _ (.head _)))
  · change ChallengeSafe H (rewriteRoot E[4] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change ChallengeSafe H (rewriteRoot E[8] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change ChallengeSafe H (rewriteRoot E[7] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change ChallengeSafe H (rewriteRoot E[5] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change ChallengeSafe H (rewriteRoot E[6] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change ChallengeSafe H (rewriteRoot E[9] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change ChallengeSafe H (rewriteRoot E[10] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change ChallengeSafe H (rewriteRoot E[11] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change ChallengeSafe H (rewriteRoot E[12] _)
    unfold rewriteRoot
    split <;> exact True.intro


theorem challengePreserves (H : Context) {r : Rule} (hr : r ∈ R ++ [freshRule]) : ChallengeStep H r := by
  change r ∈ ([R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7], R[8], R[9], R[10], R[11], R[12], R[13]] ++
    [R[14], R[15], R[16], R[17], R[18], R[19], R[20], R[21], R[22], R[23], R[24], R[25], R[26], R[27], R[28]] ++
    [R[29], R[30], R[31], R[32], R[33], R[34], R[35], R[36], R[37], R[38]] ++
    [R[39], R[40], R[41], R[42], R[43], R[44], R[45], R[46], R[47], R[48], R[49], R[50]] ++
    [R[51], R[52], R[53], R[54], R[55], R[56], R[57], R[58], R[59], R[60], R[61], R[62], R[63], R[64], R[65], R[66], R[67], R[68], R[69], R[70], R[71], R[72], R[73], R[74], R[75], R[76], R[77], R[78], R[79], R[80], R[81], R[82], R[83], R[84], R[85], R[86], R[87], R[88], R[89], R[90], R[91], R[92], R[93], R[94], R[95], R[96], R[97], R[98], freshRule]) at hr
  simp only [List.mem_append] at hr
  rcases hr with (((h | h) | h) | h) | h
  · exact setup H h
  · exact joinSteps H h
  · exact certificateSteps H h
  · exact operations H h
  · exact functions H h



end
end TPM_DAA_JoinCertify_with_fix_noBSN.JoinSecurity
