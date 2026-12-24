import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.DaaSignBsnSigningState

namespace TPM_DAA_JoinSign_withFix_BSN.Unforgeable
open Tamarin.Semantics JoinBase JoinSecurity
noncomputable section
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
  · exact ⟨freshSafe (ctx := ctx) f "x" (.head _) (by decide +kernel) (by decide +kernel),freshSafe (ctx := ctx) f "y" (.tail _ (.head _)) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨True.intro,True.intro⟩
  · exact ⟨Msg.Built.pub _,rfl,tick i,(f.firingAt ctx.valid).action _ (.head _)⟩
  · have a := (pre _ (.head _))
    exact ⟨a.1,a.2⟩
  · exact started (ctx := ctx) f "PS" "TPM_Init" ((f.firingAt ctx.valid).action _ (.head _))
  · have a := (pre _ (.head _))
    exact a
  · exact started (ctx := ctx) f "AS" "Host_Init" ((f.firingAt ctx.valid).action _ (.head _))
  · exact .inr (bound (ctx := ctx) f (pre _ (.head _)) (pre _ (.tail _ (.head _))) (pre _ (.tail _ (.tail _ (.head _)))))
  · exact .inl (bound (ctx := ctx) f (pre _ (.head _)) (pre _ (.tail _ (.head _))) (pre _ (.tail _ (.tail _ (.head _)))))
  · have a := (pre _ (.head _))
    exact issuing (ctx := ctx) f a.2
  · exact unrevealed (ctx := ctx) f


theorem enrolment (ctx : Context) {r : Rule}
    (hr : r ∈ [R[13], R[14], R[15], R[16], R[17], R[18], R[19], R[20], R[21], R[22], R[23], R[24], R[25], R[26], R[27], R[28]]) : Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  · exact ⟨trivial,⟨⟨trivial,atomicHead (ctx := ctx) f "f",constant ctx "P1"⟩,trivial⟩⟩
  · exact ⟨trivial,⟨trivial,⟨⟨trivial,trivial⟩,⟨⟨trivial,freshSafe (ctx := ctx) f "s" (.tail _ (.tail _ (.head _))) (by decide +kernel) (by decide +kernel)⟩,trivial⟩⟩⟩⟩
  · exact freshFree (ctx := ctx) f "r_cv" (.tail _ (.tail _ (.head _))) (by decide +kernel)
  · exact ⟨_,rfl⟩
  · obtain ⟨xs,eq⟩ := (pre _ (.head _)).1
    exact ⟨xs,congrArg (fun x : M => Term.app "H_k_1" [x]) eq⟩
  · exact (pre _ (.head _)).1
  · have a := pre _ (.tail _ (.tail _ (.tail _ (.head _))))
    exact a
  · have store : ∃ xs, X σ "p_tpm" = Term.app "H_k_1" [.app "H_k_4" xs] :=
      pre _ (.tail _ (.head _))
    have valid := joinHash (ctx := ctx) (n := nonce (X σ "n_J")) store
    have old : Free ctx (X σ "r_cv") := (pre _ (.head _)).1
    refine ⟨trivial,trivial,valid.1,⟨?_,fun t eq => (old t eq).elim⟩,trivial⟩
    exact fun _ _ _ _ _ _ _ _ _ _ _ eq => (valid.2 _ _ _ _ _ _ _ _ _ (congrArg rhs eq)).elim
  · have notMul : ∀ xs, Free ctx (Term.app "multp" xs) := by
      intro xs t eq
      obtain ⟨n,hf⟩ := atom (ctx := ctx) t.step "r_cv1"
      rw [show rand t.σ = _ from hf] at eq
      contradiction
    have l := freshFree (ctx := ctx) f "l" (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (by decide +kernel)
    have s := freshSafe (ctx := ctx) f "s_2" (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (by decide +kernel) (by decide +kernel)
    have hm : ∀ xs, Head ctx (Term.app "multp" xs) := by
      intro xs
      exact ⟨fun _ bad => absurd (Term.app.inj bad).1 (by decide),fun _ _ _ bad => absurd (Term.app.inj bad).1 (by decide)⟩
    exact ⟨trivial,trivial,trivial,s,
      ⟨⟨atomicHead (ctx := ctx) f "r",constant ctx "P1"⟩,
       ⟨atomicHead (ctx := ctx) f "y",other ctx "multp" _⟩,
       ⟨fun eq => (other ctx "multp" _ eq).elim,fun t eq => (notMul _ t eq).elim⟩,
       ⟨hm _,other ctx "multp" _⟩,trivial,
       ⟨fun eq => (other ctx "H_n_8" _ eq).elim,fun t eq => (l t eq).elim⟩⟩,trivial⟩
  · exact (pre _ (.head _)).2.2.2.2.1
  · exact (platformPremises (runOf ctx) f _ (.tail _ (.tail _ (.head _)))).1
  · have a := pre _ (.tail _ (.tail _ (.head _)))
    exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1⟩
  · have a := pre _ (.head _)
    exact a

theorem randomization (ctx : Context) {r : Rule}
    (hr : r ∈ [R[29], R[30], R[31], R[32], R[33], R[34], R[35], R[36]]) : Preserves ctx r := by
  intro i σ f pre q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals repeat' first
    | exact (List.not_mem_nil h).elim
    | obtain rfl | h := List.mem_cons.mp h
    | exact True.intro
  · exact ⟨pre _ (.head _),atomicHead (ctx := ctx) f "l"⟩
  · exact pre R[31].premises[0] (.head _)
  · have a := pre _ (.head _)
    exact ⟨a.1,trivial,⟨a.2,other ctx "multp" _⟩,⟨a.2,other ctx "multp" _⟩,⟨a.2,other ctx "plus" _⟩,⟨a.2,other ctx "multp" _⟩⟩
  · have a := pre _ (.head _)
    exact ⟨trivial,⟨a.2,other ctx "multp" _⟩,⟨a.2,other ctx "multp" _⟩,⟨a.2,other ctx "plus" _⟩,⟨a.2,other ctx "multp" _⟩⟩
  · have a := pre _ (.head _)
    exact a
  · exact ⟨i,σ,f,rfl⟩
  · exact ⟨i,σ,f,rfl,rfl⟩
  · have a := pre _ (.tail _ (.tail _ (.head _)))
    exact ⟨a.1,a.2.1,⟨i,σ,f,rfl,rfl⟩,a.2.2⟩
  · have a := pre _ (.tail _ (.tail _ (.head _)))
    exact a

end
end TPM_DAA_JoinSign_withFix_BSN.Unforgeable
