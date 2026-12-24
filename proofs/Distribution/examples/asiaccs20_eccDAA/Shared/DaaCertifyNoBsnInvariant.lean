import Distribution.examples.asiaccs20_eccDAA.Shared.DaaCertifyNoBsnKnowledge

namespace TPM_DAA_JoinCertify_with_fix_noBSN.Unforgeable
open Tamarin.Semantics
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

theorem platform (ctx : Context) {r : Rule}
    (hr : r ∈ [R[0], R[1], R[2], R[3], R[4], R[5], R[6], R[7], R[8], R[9], R[10], R[11], R[12]]) :
    Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  · exact ⟨(pre _ (.head _)),(pre _ (.tail _ (.head _)))⟩
  · have a := (pre _ (.head _))
    exact a
  · exact ⟨freshSafe (ctx := ctx) f "x" (.head _) (by decide +kernel),freshSafe (ctx := ctx) f "y" (.tail _ (.head _)) (by decide +kernel)⟩
  · exact ⟨True.intro,True.intro⟩
  · exact ⟨Msg.Built.pub _,rfl,tick i,(f.firingAt ctx.valid).action _ (.head _)⟩
  · have a := (pre _ (.head _))
    exact ⟨a.1,a.2⟩
  · exact started (ctx := ctx) f "PS" "TPM_Init" ((f.firingAt ctx.valid).action _ (.head _))
  · have a := (pre _ (.head _))
    exact a
  · exact started (ctx := ctx) f "AS" "Host_Init" ((f.firingAt ctx.valid).action _ (.head _))
  · exact ⟨fun eq => absurd (show (lit "createPrimary") = lit "TPM2_Certify" from eq) (by decide +kernel),
      fun eq => absurd (show (lit "createPrimary") = lit "ret_TPM2_Certify" from eq) (by decide +kernel)⟩
  · exact .inr (bound (ctx := ctx) f (pre _ (.head _)) (pre _ (.tail _ (.head _))) (pre _ (.tail _ (.tail _ (.head _)))))
  · exact .inl (bound (ctx := ctx) f (pre _ (.head _)) (pre _ (.tail _ (.head _))) (pre _ (.tail _ (.tail _ (.head _)))))
  · exact ⟨fun eq => absurd (show (lit "returnEK") = lit "TPM2_Certify" from eq) (by decide +kernel),
      fun eq => absurd (show (lit "returnEK") = lit "ret_TPM2_Certify" from eq) (by decide +kernel)⟩
  · exact ⟨fun eq => absurd (show (lit "createDAAKey") = lit "TPM2_Certify" from eq) (by decide +kernel),
      fun eq => absurd (show (lit "createDAAKey") = lit "ret_TPM2_Certify" from eq) (by decide +kernel)⟩
  · exact ⟨fun eq => absurd (show (lit "returnDAAKey") = lit "TPM2_Certify" from eq) (by decide +kernel),
      fun eq => absurd (show (lit "returnDAAKey") = lit "ret_TPM2_Certify" from eq) (by decide +kernel)⟩
  · have a := (pre _ (.head _))
    exact issuing (ctx := ctx) f a.2
  · exact unrevealed (ctx := ctx) f (pre _ (.head _))

theorem enrolment (ctx : Context) {r : Rule}
    (hr : r ∈ [R[13], R[14], R[15], R[16], R[17], R[18], R[19], R[20], R[21], R[22], R[23], R[24], R[25], R[26], R[27], R[28]]) :
    Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  · exact ⟨True.intro,⟨⟨True.intro,constant ctx "P1"⟩,True.intro⟩⟩
  · exact ⟨True.intro,⟨True.intro,⟨⟨True.intro,True.intro⟩,⟨⟨True.intro,freshSafe (ctx := ctx) f "s" (.tail _ (.tail _ (.head _))) (by decide +kernel)⟩,True.intro⟩⟩⟩⟩
  · exact ⟨fun eq => absurd (show (lit "TPM2_ActivateCredentials") = lit "TPM2_Certify" from eq) (by decide +kernel),
      fun eq => (by cases eq)⟩
  · exact ⟨fun eq => absurd (show (lit "ret_TPM2_ActivateCredentials") = lit "TPM2_Certify" from eq) (by decide +kernel),
      fun eq => absurd (show (lit "ret_TPM2_ActivateCredentials") = lit "ret_TPM2_Certify" from eq) (by decide +kernel)⟩
  · exact ⟨fun eq => absurd (show (lit "TPM2_Commit") = lit "TPM2_Certify" from eq) (by decide +kernel),
      fun eq => absurd (show (lit "TPM2_Commit") = lit "ret_TPM2_Certify" from eq) (by decide +kernel)⟩
  · exact ⟨fun eq => absurd (show (lit "retTPM2_commit") = lit "TPM2_Certify" from eq) (by decide +kernel),
      fun eq => absurd (show (lit "retTPM2_commit") = lit "ret_TPM2_Certify" from eq) (by decide +kernel)⟩
  · exact ⟨fun eq => absurd (show (lit "TPM2_Hash") = lit "TPM2_Certify" from eq) (by decide +kernel),
      fun eq => absurd (show (lit "TPM2_Hash") = lit "ret_TPM2_Certify" from eq) (by decide +kernel)⟩
  · exact ⟨fun eq => absurd (show (lit "ret_TPM2_Hash") = lit "TPM2_Certify" from eq) (by decide +kernel),
      fun eq => absurd (show (lit "ret_TPM2_Hash") = lit "ret_TPM2_Certify" from eq) (by decide +kernel)⟩
  · exact ⟨fun eq => absurd (show (lit "TPM2_Sign") = lit "TPM2_Certify" from eq) (by decide +kernel),
      fun eq => absurd (show (lit "TPM2_Sign") = lit "ret_TPM2_Certify" from eq) (by decide +kernel)⟩
  · exact ⟨X σ "p",rfl⟩
  · exact ⟨fun eq => absurd (show (lit "ret_TPM2_Sign") = lit "TPM2_Certify" from eq) (by decide +kernel),
      fun eq => absurd (show (lit "ret_TPM2_Sign") = lit "ret_TPM2_Certify" from eq) (by decide +kernel)⟩
  · have store : ∃ x, X σ "p_tpm" = Term.app "H_k_1" [x] := (pre _ (.tail _ (.head _)))
    obtain ⟨p,hp⟩ := store
    refine ⟨True.intro,True.intro,True.intro,?_,True.intro⟩
    change X σ "f" = secret ctx → Authentic ctx (X σ "r_cv")
      (.app "H_n_2" [nonce (X σ "n_J"),X σ "p_tpm"])
    rw [hp]
    exact fun _ => join ctx _
  · exact ⟨True.intro,⟨True.intro,⟨True.intro,⟨freshSafe (ctx := ctx) f "s_2" (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (by decide +kernel),⟨⟨constant ctx "P1",⟨other ctx "multp" _,⟨fun eq => (other ctx "multp" _ eq).elim,⟨other ctx "multp" _,⟨True.intro,fun eq => (other ctx "H_n_8" _ eq).elim⟩⟩⟩⟩⟩,True.intro⟩⟩⟩⟩⟩
  · exact ⟨fun eq => absurd (show (lit "TPM2_ActivateCredentials_2") = lit "TPM2_Certify" from eq) (by decide +kernel),
      fun eq => (by cases eq)⟩
  · have a := (pre _ (.head _))
    exact a.2.2.2.2.1
  · exact ⟨fun eq => absurd (show (lit "ret_TPM2_ActivateCredentials_2") = lit "TPM2_Certify" from eq) (by decide +kernel),
      fun eq => absurd (show (lit "ret_TPM2_ActivateCredentials_2") = lit "ret_TPM2_Certify" from eq) (by decide +kernel)⟩
  · have a := (pre _ (.tail _ (.tail _ (.head _))))
    exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1⟩
  · have a := (pre _ (.head _))
    exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2⟩

theorem randomization (ctx : Context) {r : Rule}
    (hr : r ∈ [R[29], R[30], R[31], R[32], R[33], R[34]]) :
    Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  · exact ⟨fun eq => absurd (show (lit "TPM2_Commit_rand") = lit "TPM2_Certify" from eq) (by decide +kernel),
      fun eq => absurd (show (lit "TPM2_Commit_rand") = lit "ret_TPM2_Certify" from eq) (by decide +kernel)⟩
  · exact ⟨True.intro,other ctx "multp" _,other ctx "multp" _,other ctx "plus" _,other ctx "multp" _⟩
  · have a := (pre _ (.head _))
    exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩
  · exact ⟨fun eq => absurd (show (lit "ret_TPM2_Commit_rand") = lit "TPM2_Certify" from eq) (by decide +kernel),
      fun eq => absurd (show (lit "ret_TPM2_Commit_rand") = lit "ret_TPM2_Certify" from eq) (by decide +kernel)⟩
  · rfl
  · exact freshSafe (ctx := ctx) f "g" (.tail _ (.head _)) (by decide +kernel)
  · have a := (pre _ (.head _))
    exact a

theorem request (ctx : Context) {r : Rule}
    (hr : r ∈ [R[35], R[36]]) :
    Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  · exact ⟨fun _ => ⟨i,σ,f,rfl,rfl,rfl,rfl,rfl⟩,
      fun eq => (by cases eq)⟩
  · have b := (pre _ (.tail _ (.head _)))
    exact ⟨⟨i,σ,f,rfl,rfl,rfl,rfl,rfl⟩,rfl,b,
      other ctx "multp" _,other ctx "multp" _,other ctx "plus" _,other ctx "multp" _⟩
  · have a := (pre _ (.head _))
    have b := (pre _ (.tail _ (.head _)))
    exact ⟨fun eq => absurd (show (lit "ret_TPM2_Certify") = lit "TPM2_Certify" from eq) (by decide +kernel),
      fun _ => produced (a.1.1 rfl) a.2 b⟩

end TPM_DAA_JoinCertify_with_fix_noBSN.Unforgeable
