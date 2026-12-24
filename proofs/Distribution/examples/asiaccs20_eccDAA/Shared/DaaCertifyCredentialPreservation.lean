import Distribution.examples.asiaccs20_eccDAA.Shared.DaaCertifyCredentialFlow
import TamarinDyLean.ProtocolProofs.BoundedInvariant

namespace TPM_DAA_JoinCertify_with_fix_noBSN.JoinSecurity
open Tamarin.Semantics Unforgeable
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem safePoint {H : Run} {x} (a : Atomic x) : SafeField H (point x) :=
  ⟨by rintro ⟨_,bad⟩; contradiction,by intros; contradiction,atomicNotCombined a⟩

private theorem setup (H : ProtectedRun) {r : Rule} (hr : r ∈ [R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7], R[8], R[9], R[10], R[11], R[12], R[13]]) : Preserves H.toRun r := by
  intro i σ early f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
    | rfl
  all_goals try (apply replyOther; first | (intro bad; exact absurd (congrArg (fun m => match m with | .pub _ => true | _ => false) bad) (by decide)) | exact of_decide_eq_true rfl)
  all_goals try ((repeat' first | exact True.intro | apply And.intro) <;> done)
  · exact pre R[0].premises[0] (.head _)
  · exact pre R[1].premises[0] (.head _)
  · exact ⟨_,rfl,i,σ,f,rfl⟩
  · have principal : X σ "I" = lit "Issuer" := pre _ (.head _)
    have event := (f.firingAt H.valid).action _ (.head _)
    have name : Q (V σ "I") = Q (lit "Issuer") := (classNorm _).symm.trans (congrArg Q principal)
    change Act H.ex "KeyReveal" [lit "Issuer_KeyReveal", V σ "I"] (tick i) at event
    simp only [Act,List.map_cons,List.map_nil,name] at event
    exact (H.hidden _ event).elim
  · exact pre R[5].premises[0] (.head _)
  · exact freshField (H := H.toRun) f "f" (.tail _ (.tail _ (.head _))) (by decide +kernel)
  · exact pre R[12].premises[0] (.head _)
  · exact ⟨trivial,⟨⟨trivial,safePoint (allocation f "f")⟩,trivial⟩⟩

private theorem joinSteps (H : ProtectedRun) {r : Rule} (hr : r ∈ [R[14], R[15], R[16], R[17], R[18], R[19], R[20], R[21], R[22], R[23], R[24], R[25], R[26], R[27], R[28]]) : Preserves H.toRun r := by
  intro i σ early f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
    | rfl
  all_goals try (apply replyOther; first | (intro bad; exact absurd (congrArg (fun m => match m with | .pub _ => true | _ => false) bad) (by decide)) | exact of_decide_eq_true rfl)
  all_goals try ((repeat' first | exact True.intro | apply And.intro) <;> done)
  · exact ⟨trivial,trivial,⟨trivial,trivial⟩,⟨trivial,freshField (H := H.toRun) f "s" (.tail _ (.tail _ (.head _))) (by decide +kernel)⟩,trivial⟩
  · exact ⟨trivial,trivial,trivial,hashResponse H.toRun _ _ _,trivial⟩
  · obtain ⟨a,b,c,d,j⟩ := certifiedFields (H := H.toRun) f early
    exact ⟨trivial,trivial,trivial,freshField (H := H.toRun) f "s_2" (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (by decide +kernel),⟨a,b,c,d,trivial,j⟩,trivial⟩
  · exact (pre _ (.head _)).2.2.2.2.1
  · have z := pre _ (.tail _ (.tail _ (.head _)))
    exact ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1⟩
  · exact pre R[28].premises[0] (.head _)

private theorem certificateSteps (H : ProtectedRun) {r : Rule} (hr : r ∈ [R[29], R[30], R[31], R[32], R[33], R[34], R[35], R[36], R[37], R[38]]) : Preserves H.toRun r := by
  intro i σ early f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
    | rfl
  all_goals try (apply replyOther; first | (intro bad; exact absurd (congrArg (fun m => match m with | .pub _ => true | _ => false) bad) (by decide)) | exact of_decide_eq_true rfl)
  all_goals try ((repeat' first | exact True.intro | apply And.intro) <;> done)
  all_goals first
    | exact pre R[30].premises[0] (.head _)
    | exact pre R[32].premises[1] (.tail _ (.head _))
    | exact pre R[34].premises[0] (.head _)
    | exact pre R[35].premises[1] (.tail _ (.head _))
    | exact freshField (H := H.toRun) f "g" (.tail _ (.head _)) (by decide +kernel)
    | (have l := freshField (H := H.toRun) f "l" (.tail _ (.head _)) (by decide +kernel)
       first | exact ⟨trivial,safeProduct l _,safeProduct l _,safeProduct l _,safeProduct l _⟩ | exact ⟨safeProduct l _,safeProduct l _,safeProduct l _,safeProduct l _⟩)
    | (intro a b s n eq
       have same := congrArg (fun m => atArg 0 (atArg 1 (atArg 1 m))) eq
       change _ = s at same
       rw [← same]
       exact hashResponse H.toRun _ _ _)
    | (have reply := pre _ (.head _)
       have data := pre _ (.tail _ (.head _))
       exact ⟨trivial,trivial,trivial,data.1,data.2.1,data.2.2.1,data.2.2.2,trivial,reply _ _ _ _ rfl,trivial⟩)

private theorem operations (H : ProtectedRun) {r : Rule}
    (hr : r ∈ [R[39], R[40], R[41], R[42], R[43], R[44], R[45], R[46], R[47], R[48], R[49], R[50]]) :
    Preserves H.toRun r := by
  intro i σ early f pre q h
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
  · exact freshField (H := H.toRun) f "x" (.head _) (by decide +kernel)
  · obtain ⟨p,hp⟩ := f.sorted ⟨"x",.pub⟩
    change SafeField H.toRun (norm (Pub σ "x"))
    unfold Pub
    rw [hp]
    exact True.intro
  · exact ⟨(pre _ (.head _)),(pre _ (.tail _ (.head _)))⟩
  · exact fieldFirst (H := H.toRun) (x := X σ "x1") (pre _ (.head _))
  · exact fieldLast (H := H.toRun) (x := X σ "x1") (pre _ (.head _))
  · have a := (pre _ (.head _))
    exact a
  · exact fieldAsymmetric (H := H.toRun) (x := X σ "x1") (pre _ (.head _)) (X σ "x2")
  · have a := (pre _ (.head _))
    exact a
  · exact fieldSymmetric (H := H.toRun) (x := X σ "x1") (pre _ (.head _)) (X σ "x2")

private theorem functions (H : ProtectedRun) {r : Rule}
    (hr : r ∈ [R[51], R[52], R[53], R[54], R[55], R[56], R[57], R[58], R[59], R[60], R[61], R[62], R[63], R[64], R[65], R[66], R[67], R[68], R[69], R[70], R[71], R[72], R[73], R[74], R[75], R[76], R[77], R[78], R[79], R[80], R[81], R[82], R[83], R[84], R[85], R[86], R[87], R[88], R[89], R[90], R[91], R[92], R[93], R[94], R[95], R[96], R[97], R[98], freshRule]) :
    Preserves H.toRun r := by
  intro i σ early f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  · exact safeProduct (H := H.toRun) (x := X σ "x1") (pre _ (.head _)) (X σ "x2")
  · exact safeSum (H := H.toRun) (X σ "x1") (ok := pre _ (.tail _ (.head _)))
  · change SafeField H.toRun (rewriteRoot E[4] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change SafeField H.toRun (rewriteRoot E[8] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change SafeField H.toRun (rewriteRoot E[7] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change SafeField H.toRun (rewriteRoot E[5] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change SafeField H.toRun (rewriteRoot E[6] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change SafeField H.toRun (rewriteRoot E[9] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change SafeField H.toRun (rewriteRoot E[10] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change SafeField H.toRun (rewriteRoot E[11] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change SafeField H.toRun (rewriteRoot E[12] _)
    unfold rewriteRoot
    split <;> exact True.intro


theorem preserves (H : ProtectedRun) {r : Rule} (hr : r ∈ R ++ [freshRule]) : Preserves H.toRun r := by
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


theorem originalCredentials (H : ProtectedRun) {i σ} (fire : Fire H.ex i R[27] σ) (when_ : i ≤ H.deadline) :
    ∃ j τ, j < H.deadline ∧ Fire H.ex j R[24] τ ∧ X τ "f" = F σ "f" ∧
      credential (issuedA τ) (issuedB τ) (issuedC τ) (issuedD τ) = item σ := by
  have pre := fire.premise_before H.valid (Holds H.toRun) (fun lt f hr ps q hq =>
    preserves H hr lt f ps q (List.mem_append_left _ hq)) when_
  obtain ⟨y,pk,key⟩ := pre _ (.tail _ (.head _))
  have eqY : X σ "y" = y := congrArg (atArg 0) pk
  obtain ⟨l,r,b,sig,pointEq,creds⟩ := readSignature H.toRun fire
  have data := pre _ (.tail _ (.tail _ (.head _)))
  have hb : SafeField H.toRun (X σ "B") := data.2.1
  have hj : SafeField H.toRun (X σ "j") := data.2.2.2.2.2
  rw [b,eqY] at hb
  have fresh := hb.2.1 r (lit "P1") rfl key
  rw [sig,eqY] at hj
  obtain ⟨j,τ,lt,issued,same⟩ := hj _ _ _ rfl key fresh
  rw [← same] at pointEq creds
  exact ⟨j,τ,lt,issued,congrArg (atArg 0) pointEq,creds⟩

end
end TPM_DAA_JoinCertify_with_fix_noBSN.JoinSecurity
