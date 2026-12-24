import Distribution.examples.asiaccs20_eccDAA.Shared.DaaCertifyCredentialTransport

namespace TPM_DAA_JoinCertify_with_fix_noBSN.CredentialPrivacy
open Tamarin.Semantics Unforgeable JoinSecurity
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

private theorem setup (H : Session) {r : Rule} (hr : r ∈ [R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7], R[8], R[9], R[10], R[11], R[12], R[13]]) : Step H r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
    | rfl
  all_goals try ((repeat' first | exact True.intro | apply And.intro) <;> done)
  · exact pre R[0].premises[0] (.head _)
  · exact pre R[1].premises[0] (.head _)
  · have principal : X σ "I" = lit "Issuer" := pre _ (.head _)
    have event := (f.firingAt H.valid).action _ (.head _)
    have name : Q (V σ "I") = Q (lit "Issuer") := (classNorm _).symm.trans (congrArg Q principal)
    change Act H.ex "KeyReveal" [lit "Issuer_KeyReveal", V σ "I"] (tick i) at event
    simp only [Act,List.map_cons,List.map_nil,name] at event
    exact (H.hiddenIssuer _ event).elim
  · exact pre R[5].premises[0] (.head _)
  · intro eq
    have reveal := normalized (xs := (R[9].actions[1].inst E σ).args) ((f.firingAt H.valid).action R[9].actions[1] (List.getElem_mem ..))
    apply H.hiddenKey "TPM_EKReveal_pke" (tick i)
    rw [← eq]; exact reveal
  · exact ⟨trivial,fun _ => (freshApart (H := H) f "f" (by decide +kernel) (by decide +kernel) (by decide +kernel)).1⟩
  · exact freshSafe (H := H) f "f" (freshApart (H := H) f "f" (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · exact pre R[12].premises[0] (.head _)
  · have data := pre _ (.head _)
    change Safe H.s (pair (lit "DAA_public_data") (point (F σ "f"))) at data
    exact ⟨trivial,data,trivial⟩

private theorem joinSteps (H : Session) {r : Rule} (hr : r ∈ [R[14], R[15], R[16], R[17], R[18], R[19], R[20], R[21], R[22], R[23], R[24], R[25], R[26], R[27], R[28]]) : Step H r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
    | rfl
  all_goals try ((repeat' first | exact True.intro | apply And.intro) <;> done)
  · have key := freshApart (H := H) f "K_1" (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have seed := freshApart (H := H) f "s" (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact ⟨trivial,trivial,Or.inr ⟨trivial,key.2.2.1⟩,Or.inr ⟨trivial,freshSafe (H := H) f "s" seed⟩,trivial⟩
  · have data := pre _ (.head _)
    exact data.2.2.1
  · apply lastPart
    apply symmetric (s := H.s) (x := Term.app "senc" [pair (lit "1") (curly (X σ "K_1")),X σ "k_e"]) (pre _ (.head _))
    intro eq; contradiction
  · exact pre R[17].premises[0] (.head _)
  · have key := pre _ (.tail _ (.tail _ (.head _)))
    change Safe H.s (curly (X σ "K_1")) at key
    exact ⟨key,trivial,trivial,trivial,trivial⟩
  · exact issuance H f
  · exact publicCredentials (H := H) f
  · rcases pre R[28].premises[0] (.head _) with ok|eq
    · exact ok
    · have reveal := normalized (xs := (R[28].actions[2].inst E σ).args) ((f.firingAt H.valid).action R[28].actions[2] (List.getElem_mem ..))
      apply False.elim
      apply H.hiddenKey "PKE_OrgCred_Reveal" (tick i)
      change ek (X σ "TPM_EK_Seed") = ek (.fresh H.s.endorsement) at eq
      rw [← eq]; exact reveal

private theorem signing (H : Session) {r : Rule} (hr : r ∈ [R[29], R[30], R[31], R[32], R[33], R[34], R[35], R[36], R[37], R[38]]) : Step H r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
    | rfl
  all_goals try ((repeat' first | exact True.intro | apply And.intro) <;> done)
  all_goals first
    | exact pre R[30].premises[0] (.head _)
    | exact pre R[32].premises[1] (List.getElem_mem ..)
    | exact pre R[34].premises[0] (.head _)
    | exact pre R[35].premises[1] (List.getElem_mem ..)
    | exact freshSafe (H := H) f "g" (freshApart (H := H) f "g" (by decide +kernel) (by decide +kernel) (by decide +kernel))
    | (have l := freshApart (H := H) f "l" (by decide +kernel) (by decide +kernel) (by decide +kernel)
       first | exact ⟨trivial,fun _ => l.1,fun _ => l.1,fun _ => l.1,fun _ => l.1⟩
             | exact ⟨fun _ => l.1,fun _ => l.1,fun _ => l.1,fun _ => l.1⟩)
    | (have creds := pre R[37].premises[1] (List.getElem_mem ..)
       exact ⟨trivial,trivial,trivial,creds.1,creds.2.1,creds.2.2.1,creds.2.2.2,trivial,trivial,trivial⟩)

private theorem operations (H : Session) {r : Rule} (hr : r ∈ [R[39], R[40], R[41], R[42], R[43], R[44], R[45], R[46], R[47], R[48], R[49], R[50]]) : Step H r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
    | rfl
  all_goals try ((repeat' first | exact True.intro | apply And.intro) <;> done)
  · exact pre R[39].premises[0] (.head _)
  · exact pre R[40].premises[0] (.head _)
  · exact pre R[40].premises[0] (.head _)
  · exact freshSafe (H := H) f "x" (freshApart (H := H) f "x" (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · obtain ⟨p,hp⟩ := f.sorted ⟨"x",.pub⟩
    change Safe H.s (norm (Pub σ "x"))
    unfold Pub; rw [hp]; trivial
  · exact ⟨pre _ (.head _),pre _ (.tail _ (.head _))⟩
  · exact firstPart (x := X σ "x1") (pre _ (.head _))
  · exact lastPart (x := X σ "x1") (pre _ (.head _))
  · exact Or.inr (pre _ (.head _))
  · exact asymmetric (x := X σ "x1") (y := X σ "x2") (pre _ (.head _)) (pre _ (.tail _ (.head _)))
  · exact Or.inr (pre _ (.head _))
  · exact symmetric (x := X σ "x1") (y := X σ "x2") (pre _ (.head _)) (pre _ (.tail _ (.head _)))

private theorem functions (H : Session) {r : Rule} (hr : r ∈ [R[51], R[52], R[53], R[54], R[55], R[56], R[57], R[58], R[59], R[60], R[61], R[62], R[63], R[64], R[65], R[66], R[67], R[68], R[69], R[70], R[71], R[72], R[73], R[74], R[75], R[76], R[77], R[78], R[79], R[80], R[81], R[82], R[83], R[84], R[85], R[86], R[87], R[88], R[89], R[90], R[91], R[92], R[93], R[94], R[95], R[96], R[97], R[98], freshRule]) : Step H r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
    | rfl
  all_goals try ((repeat' first | exact True.intro | apply And.intro) <;> done)
  · exact (separate (s := H.s) (x := X σ "x1") (pre _ (.head _))).2.2.2
  · exact (separate (s := H.s) (x := X σ "x1") (pre _ (.head _))).2.1
  · exact fun _ => (separate (s := H.s) (x := X σ "x1") (pre _ (.head _))).1
  · exact (separate (s := H.s) (x := X σ "x1") (pre _ (.head _))).2.2.1
  · change Safe H.s (rewriteRoot E[4] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Safe H.s (rewriteRoot E[8] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Safe H.s (rewriteRoot E[7] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Safe H.s (rewriteRoot E[5] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Safe H.s (rewriteRoot E[6] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Safe H.s (rewriteRoot E[9] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Safe H.s (rewriteRoot E[10] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Safe H.s (rewriteRoot E[11] _)
    unfold rewriteRoot
    split <;> exact True.intro
  · change Safe H.s (rewriteRoot E[12] _)
    unfold rewriteRoot
    split <;> exact True.intro

theorem preserves (H : Session) {r : Rule} (hr : r ∈ R ++ [freshRule]) : Step H r := by
  change r ∈ ([R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7], R[8], R[9], R[10], R[11], R[12], R[13]] ++
    [R[14], R[15], R[16], R[17], R[18], R[19], R[20], R[21], R[22], R[23], R[24], R[25], R[26], R[27], R[28]] ++
    [R[29], R[30], R[31], R[32], R[33], R[34], R[35], R[36], R[37], R[38]] ++
    [R[39], R[40], R[41], R[42], R[43], R[44], R[45], R[46], R[47], R[48], R[49], R[50]] ++
    [R[51], R[52], R[53], R[54], R[55], R[56], R[57], R[58], R[59], R[60], R[61], R[62], R[63], R[64], R[65], R[66], R[67], R[68], R[69], R[70], R[71], R[72], R[73], R[74], R[75], R[76], R[77], R[78], R[79], R[80], R[81], R[82], R[83], R[84], R[85], R[86], R[87], R[88], R[89], R[90], R[91], R[92], R[93], R[94], R[95], R[96], R[97], R[98], freshRule]) at hr
  simp only [List.mem_append] at hr
  rcases hr with (((h | h) | h) | h) | h
  · exact setup H h
  · exact joinSteps H h
  · exact signing H h
  · exact operations H h
  · exact functions H h


end
end TPM_DAA_JoinCertify_with_fix_noBSN.CredentialPrivacy
