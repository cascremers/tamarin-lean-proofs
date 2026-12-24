import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.DaaSignBsnSigningPackets

namespace TPM_DAA_JoinSign_withFix_BSN.Unforgeable
open Tamarin.Semantics JoinBase JoinSecurity
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

variable {ctx : Context} {i j : Nat} {σ τ : GS} {x y z a b c d m r n h f p u k s : M}

abbrev Signed (ctx : Context) (r h : M) := ∃ i σ, Fire ctx.ex i R[38] σ ∧
  FromCommit ctx (rand σ) ∧ F σ "f" = secret ctx ∧ r = rand σ ∧ h = nonceHash σ
abbrev Auth (ctx : Context) (r h f : M) :=
  (f = secret ctx → ∀ n m a b c d g v w e, h = hash n (digest m a b c d g v w e) → Signed ctx r h) ∧
  (∀ t : Target ctx, r = rand t.σ → h = nonceHash t.σ)
abbrev Head (ctx : Context) (x : M) :=
  SafeHash ctx x ∧ ∀ r h f, x = response r h f → Auth ctx r h f
abbrev Factor (ctx : Context) (x : M) := ∀ y z, x = mul y z → Head ctx y

def Safe (ctx : Context) : M → Prop
  | .fresh x => Term.fresh x ≠ secret ctx ∧ Free ctx (Term.fresh x)
  | .app "pair" [x,y] => Safe ctx x ∧ Safe ctx y
  | .app "aenc" [x,_] | .app "senc" [x,_] => Safe ctx x
  | .app "multp" [x,y] => Head ctx x ∧ y ≠ secret ctx
  | .app "minus" [x,y] => Factor ctx x ∧ Factor ctx y
  | .app "plus" [r,.app "multp" [h,f]] => Auth ctx r h f
  | .app "E_S" [r,_] => Free ctx r
  | .app "H_k_9" [_,_,_,_,_,_,_,_,e] => ∀ t : Target ctx, e ≠ point (rand t.σ) t.b
  | .app "H_k_1" [c] => ∀ t : Target ctx, c ≠ lhs (X t.σ "c_tpm")
  | .app "H_n_2" [n,c] => SafeHash ctx (hash n c)
  | _ => True

theorem notSecret (h : Safe ctx x) : x ≠ secret ctx := by
  intro eq
  obtain ⟨n,hf⟩ := known ctx
  rw [eq,hf] at h
  exact h.1 hf.symm

theorem free (h : Safe ctx x) : Free ctx x := by
  intro t eq
  obtain ⟨n,hf⟩ := atom (ctx := ctx) t.step "r_cv1"
  rw [eq,show rand t.σ = _ from hf] at h
  exact h.2 t hf.symm

theorem headSafe (h : Safe ctx x) : Head ctx x := by
  constructor
  · intro t eq
    rw [eq] at h
    exact h t rfl
  · rintro a b c rfl
    exact h

theorem factorSafe (h : Safe ctx x) : Factor ctx x := by
  rintro a b rfl
  exact h.1

theorem safeMul (hx : Safe ctx x) (hy : Safe ctx y) : Safe ctx (mul x y) :=
  ⟨headSafe hx,notSecret hy⟩

theorem safePlus (hx : Safe ctx x) (hy : Safe ctx y) : Safe ctx (plus x y) := by
  by_cases shape : ∃ a b, y = mul a b
  · obtain ⟨a,b,rfl⟩ := shape
    exact ⟨fun eq => (hy.2 eq).elim,fun t eq => (free hx t eq).elim⟩
  · unfold plus
    rw [Safe]
    all_goals try exact True.intro
    all_goals try (intros; exact absurd (Term.app.inj (by assumption)).1 (by decide +kernel))
    · intros; contradiction
    · intro r a b eq
      exact shape ⟨a,b,(List.cons.inj (List.cons.inj (Term.app.inj eq).2).2).1⟩

theorem safeNine {g v w : M} (he : Safe ctx x) : Safe ctx (.app "H_k_9" [m,a,b,c,d,g,v,w,x]) := by
  intro t eq
  rw [eq] at he
  exact he t rfl

theorem safeCalc (hx : Safe ctx x) : Safe ctx (reduce "calcE_S" [x]) := by
  change Safe ctx (rewriteRoot E[8] _)
  unfold rewriteRoot
  split
  · rename_i yes
    have eq := (List.cons.inj (Term.app.inj yes.choose_spec).2).1
    rw [eq] at hx
    intro t bad
    have auth := (hx.1 _ _ rfl).2 _ _ _ rfl
    exact (hx.2 _ _ rfl).1 t (auth.2 t bad)
  · exact True.intro

theorem fromReply (reply : Reply ctx p u n (response r h f)) : Auth ctx r h f := by
  obtain ⟨i,σ,step,_,eq,origin,_⟩ := reply
  have er : r = rand σ := congrArg lhs eq
  have eh : h = nonceHash σ := congrArg scalarH eq
  have ef : f = F σ "f" := congrArg scalarF eq
  refine ⟨fun key _ _ _ _ _ _ _ _ _ _ _ => ⟨i,σ,step,origin,ef.symm.trans key,er,eh⟩,?_⟩
  intro t same
  have ij := oneSigner (ctx := ctx) step t.step (er.symm.trans same)
  subst i
  let field := fun g : GroundRuleInstance FV PV E =>
    scalarH (responseHash (view (((g.conclusions[0]?.map Fact.args).getD []).getD 2 (Q (lit "missing")))))
  exact eh.trans (congrArg field (step.same.symm.trans t.step.same))

theorem replyHead (reply : Reply ctx p u n (response r h f)) : Head ctx f := by
  obtain ⟨i,σ,step,_,eq,_⟩ := reply
  have ef : f = F σ "f" := congrArg scalarF eq
  obtain ⟨n,hn⟩ := atom (ctx := ctx) step "f"
  rw [ef,hn]
  exact ⟨fun _ bad => (by cases bad),fun _ _ _ bad => by cases bad⟩

end
end TPM_DAA_JoinSign_withFix_BSN.Unforgeable
