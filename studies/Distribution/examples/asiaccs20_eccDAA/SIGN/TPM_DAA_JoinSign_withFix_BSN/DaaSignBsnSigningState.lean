import Distribution.examples.asiaccs20_eccDAA.SIGN.TPM_DAA_JoinSign_withFix_BSN.DaaSignBsnSigningSafety

namespace TPM_DAA_JoinSign_withFix_BSN.Unforgeable
open Tamarin.Semantics JoinBase JoinSecurity
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

variable {ctx : Context} {i j : Nat} {σ τ : GS} {x y z a b c d m r n h f p u k s : M}

theorem freshFree {rule} (fire : Fire ctx.ex i rule σ) (s : String)
    (fr : ⟨"Fr",false,[Q (Fr σ s)]⟩ ∈ (rule.inst E σ).premises)
    (different : (rule.actions[0]?.map Fact.name) ≠ some "TPMCommitRandomised") :
    Free ctx (F σ s) := by
  intro t same
  obtain ⟨j,τ,g,e⟩ := t.fromCommit
  have eq : Q (Fr σ s) = Q (Fr τ "r_cv1") :=
    (classNorm _).symm.trans ((congrArg Q (same.trans e)).trans (classNorm _))
  have ij := ctx.ex.fresh_consumers_unique ctx.valid (fun rr hr p hp => bne_iff_ne.mp
    (List.all_eq_true.mp (List.all_eq_true.mp clean rr hr) p hp)) (Q (Fr σ s)) fire.within g.within
    (fire.same ▸ fr) (by rw [eq,g.same]; exact .tail _ (.tail _ (.tail _ (.head _))))
  subst i
  have both := congrArg (fun r : GroundRuleInstance FV PV E => r.actions[0]?.map Fact.name)
    (fire.same.symm.trans g.same)
  apply different
  change ((rule.actions.map (Fact.inst E σ))[0]?.map Fact.name) = some "TPMCommitRandomised" at both
  simpa only [List.getElem?_map,Option.map_map,Function.comp_def,Fact.inst] using both

theorem freshSafe {rule} (fire : Fire ctx.ex i rule σ) (s : String)
    (fr : ⟨"Fr",false,[Q (Fr σ s)]⟩ ∈ (rule.inst E σ).premises)
    (different : (rule.actions[1]?.map Fact.name) ≠ some "DeriveDAAKey")
    (distinct : (rule.actions[0]?.map Fact.name) ≠ some "TPMCommitRandomised") :
    Safe ctx (F σ s) := by
  have h := challengeNonsecret (challengeFresh (ctx := ctx) fire s fr different)
  have g := freshFree (ctx := ctx) fire s fr distinct
  obtain ⟨n,hn⟩ := atom (ctx := ctx) fire s
  rw [hn] at h g ⊢
  exact ⟨h,g⟩

theorem atomicHead {rule} (fire : Fire ctx.ex i rule σ) (s : String) :
    Head ctx (F σ s) := by
  obtain ⟨n,hn⟩ := atom (ctx := ctx) fire s
  rw [hn]
  exact ⟨fun _ bad => (by cases bad),fun _ _ _ bad => by cases bad⟩

theorem joinHash (h : ∃ xs, x = Term.app "H_k_1" [.app "H_k_4" xs]) :
    SafeHash ctx (hash n x) ∧ ∀ m a b c d j k l e, x ≠ digest m a b c d j k l e := by
  obtain ⟨xs,rfl⟩ := h
  have bad : ∀ m a b c d j k l e, Term.app "H_k_1" [.app "H_k_4" xs] ≠ digest m a b c d j k l e := by
    intro m a b c d j k l e eq
    exact absurd (Term.app.inj (List.cons.inj (Term.app.inj eq).2).1).1 (by decide)
  exact ⟨fun t eq => bad _ _ _ _ _ _ _ _ _ ((congrArg rhs eq).trans t.code),bad⟩

theorem splitFirst {x : M} (h : Safe ctx x) : Safe ctx (reduce "fst" [x]) := by
  change Safe ctx (rewriteRoot E[0] (.app "fst" [x]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = pair (yes.choose 0) (yes.choose 1) := (List.cons.inj (Term.app.inj yes.choose_spec).2).1
    rw [e] at h
    exact h.1
  · exact True.intro

theorem splitLast {x : M} (h : Safe ctx x) : Safe ctx (reduce "snd" [x]) := by
  change Safe ctx (rewriteRoot E[1] (.app "snd" [x]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = pair (yes.choose 0) (yes.choose 1) := (List.cons.inj (Term.app.inj yes.choose_spec).2).1
    rw [e] at h
    exact h.2
  · exact True.intro

theorem asymmetric {x : M} (h : Safe ctx x) (y : M) : Safe ctx (reduce "adec" [x,y]) := by
  change Safe ctx (rewriteRoot E[2] (.app "adec" [x,y]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = Term.app "aenc" [yes.choose 0,.app "pk" [yes.choose 1]] :=
      (List.cons.inj (Term.app.inj yes.choose_spec).2).1
    rw [e] at h
    exact h
  · exact True.intro

theorem symmetric {x : M} (h : Safe ctx x) (y : M) : Safe ctx (reduce "sdec" [x,y]) := by
  change Safe ctx (rewriteRoot E[3] (.app "sdec" [x,y]))
  unfold rewriteRoot
  split
  · rename_i yes
    have e : x = Term.app "senc" [yes.choose 0,yes.choose 1] :=
      (List.cons.inj (Term.app.inj yes.choose_spec).2).1
    rw [e] at h
    exact h
  · exact True.intro


abbrev Channel (ctx : Context) (p u m : M) :=
  if endTag m == "ret_TPM2_Sign_2".toUTF8 then Reply ctx p u (lhs m) (responseHash m)
  else if endTag m == "ret_TPM2_Sign".toUTF8 then Free ctx (lhs (responseHash m))
  else if endTag m == "TPM2_Hash".toUTF8 then ∃ xs, lhs m = Term.app "H_k_4" xs
  else if endTag m == "ret_TPM2_Hash".toUTF8 then ∃ xs, lhs m = Term.app "H_k_1" [.app "H_k_4" xs]
  else True

abbrev Credentials (ctx : Context) (a b c d : M) :=
  Safe ctx a ∧ Safe ctx b ∧ Safe ctx c ∧ Safe ctx d


def state (ctx : Context) (name : String) (xs : List M) : Prop :=
  let v := pos xs
  match name with
  | "K" | "In" | "Out" => Safe ctx (v 0)
  | "Issuer_Initialised" => Started ctx "Issuer_Init" (v 0)
  | "TPM_Initialised" => Started ctx "TPM_Init" (v 0)
  | "Host_Initialised" => Started ctx "Host_Init" (v 0)
  | "F_Paired" => Linked ctx (v 0) (v 1)
  | "Out_S" => Channel ctx (v 0) (v 1) (v 2)
  | "Sec" | "In_S" => Channel ctx (v 0) (v 1) (v 2) ∧ Linked ctx (v 0) (v 1)
  | "Ltk" => Safe ctx (v 1) ∧ Safe ctx (v 2)
  | "TPM_AES_Key" => Safe ctx (v 1)
  | "TPM_DAA_SK" => Issued ctx (v 0) (v 1) (v 2)
  | "Host_Store_P_TPM" => ∃ xs, v 1 = Term.app "H_k_1" [.app "H_k_4" xs]
  | "TPM_CV_E" => Free ctx (v 2)
  | "TPM_Commit_RCV1" | "TPM_c_tkt" => FromCommit ctx (v 4)
  | "Host_State_06" => Safe ctx (v 4)
  | "Host_Org_Creds" => Credentials ctx (v 3) (v 4) (v 5) (v 6)
  | "Host_State_RNDCreds" => Device ctx.ex (v 0) (v 2)
  | "Host_Random_Credentials" | "Host_State_07" => Device ctx.ex (v 0) (v 2) ∧ Head ctx (lhs (v 3))
  | "Host_Rnd_Creds" => Safe ctx (v 3) ∧ Credentials ctx (v 4) (v 5) (v 6) (v 7)
  | "Host_State_08" => Device ctx.ex (v 0) (v 2) ∧ Safe ctx (v 3) ∧ Credentials ctx (v 4) (v 5) (v 6) (v 7)
  | "Host_State_09" => Device ctx.ex (v 0) (v 2) ∧ Safe ctx (v 4) ∧ Request ctx (v 2) (stateDigest xs) ∧
      Credentials ctx (v 5) (v 6) (v 7) (v 8)
  | "Host_cv1" => Request ctx (v 2) (.app "H_k_1" [v 3])
  | "Host_Store_C_TPM" => Request ctx (v 2) (v 3)
  | _ => True

abbrev HoldsAt (ctx : Context) (p : GFact FV PV E) := state ctx p.name (p.args.map view)
abbrev Preserves (ctx : Context) (r : Rule) :=
  ∀ {i σ}, Fire ctx.ex i r σ →
    (∀ p ∈ r.premises, HoldsAt ctx (p.inst E σ)) →
    ∀ q ∈ r.conclusions ++ r.actions, HoldsAt ctx (q.inst E σ)

variable {ctx : Context} {i : Nat} {r : Rule} {σ : GS} {x : M}

theorem started (f : Fire ctx.ex i r σ) (s name : String)
    (action : Act ctx.ex name [Pub σ s] (tick i)) : Started ctx name (P σ s) := by
  obtain ⟨p,h⟩ := f.sorted ⟨s,.pub⟩
  unfold P Pub
  rw [h]
  refine ⟨.pub _,rfl,tick i,?_⟩
  unfold Pub at action
  rw [h] at action
  exact action

theorem bound (f : Fire ctx.ex i R[7] σ) (a : Started ctx "TPM_Init" (P σ "PS"))
    (b : Started ctx "Host_Init" (P σ "AS")) (c : Started ctx "Issuer_Init" (X σ "I")) :
    Bound ctx (P σ "PS") (P σ "AS") :=
  ⟨a,b,_,c,tick i,event (ctx := ctx) (i := i) "Bind" (R[7].actions[0].inst E σ).args
    ((f.firingAt ctx.valid).action _ (.head _))⟩


theorem unrevealed (f : Fire ctx.ex i R[12] σ) : Safe ctx (F σ "f") := by
  have h := challengeNonsecret (ddaUnrevealed (ctx := ctx) f)
  obtain ⟨_,i,τ,made,_,_,eq⟩ := platformPremises (runOf ctx) f _ (.head _)
  have g := freshFree (ctx := ctx) made "f" (.tail _ (.tail _ (.head _))) (by decide +kernel)
  change F τ "f" = F σ "f" at eq
  rw [eq] at g
  obtain ⟨n,hn⟩ := atom (ctx := ctx) f "f"
  rw [hn] at h g ⊢
  exact ⟨h,g⟩

end
end TPM_DAA_JoinSign_withFix_BSN.Unforgeable
