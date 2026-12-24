import Distribution.examples.sapic.manual_proofs.Yubikey.Shared.YubiHistory

namespace Yubikey.Counter
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {ex : X} {i j : Nat} {σ τ : S} (valid : Valid ex) (adm : Admits ex)

def Update (ex : X) (p s k t : C) (i : Nat) :=
  ∃ σ, Fire ex i r18 σ ∧ pid σ = p ∧ sid σ = s ∧ key σ = k ∧ tc σ = t

def Initial (ex : X) (p s k : C) (i : Nat) :=
  ∃ σ, Fire ex i r28 σ ∧ pid σ = p ∧ sid σ = s ∧ key σ = k

def Current (ex : X) (p s k t : C) (i : Nat) := Initial ex p s k i ∨ Update ex p s k t i

theorem written (f : Fire ex i r18 σ) (vld : Valid ex) :
    Written ex (v σ "L_pid") (value σ (v σ "tc")) (time i) :=
  (f.firingAt vld).action r18.actions[0] (.head _)

theorem value_built (f : Fire ex i r18 σ) : (value σ (v σ "tc")).Built T.sig :=
  buildPair (f.sorted ⟨"secretid",.msg⟩) (buildPair (f.sorted ⟨"k",.msg⟩) (f.sorted ⟨"tc",.msg⟩))

include valid in
theorem update_login (f : Fire ex i r18 σ) : ∃ j τ, j < i ∧ Fire ex j r17 τ ∧ data τ = data σ := by
  obtain ⟨j,τ,lt,g,eq⟩ := prev valid f r18.premises[0] (.head _) r17 r17.conclusions[0] rfl
  exact ⟨j,τ,lt,g,(match_checked eq).1⟩

theorem same_login (f : Fire ex i r17 σ) (g : Fire ex i r17 τ) : data σ = data τ := by
  have eq := f.same.symm.trans g.same
  have e := (List.cons.inj (congrArg GroundRuleInstance.premises eq)).1
  exact (match_checked (congrArg (fun z : F => z.args) e)).1

theorem same_write (f : Fire ex i r18 σ) (g : Fire ex i r18 τ) : data σ = data τ := by
  have eq := f.same.symm.trans g.same
  have e := (List.cons.inj (congrArg GroundRuleInstance.premises eq)).1
  exact (match_checked (congrArg (fun z : F => z.args) e)).1

include valid in
theorem server_origin {w : Rat} (h : Passed ex i (data σ) (old σ))
    (ins : Written ex (v σ "L_pid") (tuple σ) w) :
    ∃ n, w = time n ∧ Current ex (pid σ) (sid σ) (key σ) (old σ) n := by
  obtain ⟨ep,found,τ,n,f,rfl,eq⟩ := Execution.fired_of_action (T := T) valid ins
  change ep ∈ [(r18,r18.actions[0]),(r28,r28.actions[0]),(r29,r29.actions[0]),
    (r38,r38.actions[0]),(r44,r44.actions[0])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl | rfl | rfl | rfl
  all_goals have storeEq := (List.cons.inj (congrArg (fun z : F => z.args) eq)).1
  all_goals have valEq := (List.cons.inj (List.cons.inj (congrArg (fun z : F => z.args) eq)).2).1
  · have entry : (data σ).entry = cls (value τ (v τ "tc")) := valEq.symm
    obtain ⟨hs,hk⟩ := h.2.1 (v τ "secretid") (v τ "k") (v τ "tc") entry
    have ht := h.2.2 (v τ "secretid") (v τ "k") (v τ "tc") entry
    exact ⟨n,rfl,Or.inr ⟨τ,f,(parts (a := lit "Server") (b := v τ "L_pid")
      (c := lit "Server") (d := v σ "L_pid") storeEq).2,hs.symm,hk.symm,ht.symm⟩⟩
  · have entry : (data σ).entry = cls (value τ (lit "zero")) := valEq.symm
    obtain ⟨hs,hk⟩ := h.2.1 (v τ "secretid") (v τ "k") (lit "zero") entry
    exact ⟨n,rfl,Or.inl ⟨τ,f,(parts (a := lit "Server") (b := v τ "L_pid")
      (c := lit "Server") (d := v σ "L_pid") storeEq).2,hs.symm,hk.symm⟩⟩
  all_goals exact (other_store (x := v τ "L_pid") (y := v σ "L_pid") storeEq).elim

/-- The selected server entry is the latest write at lookup time. -/
def Latest (ex : X) (p : C) (n r : Nat) :=
  ∀ j τ, Fire ex j r18 τ → pid τ = p → j < r → j ≤ n

structure Snapshot (ex : X) (i : Nat) (σ : S) (l r n : Nat) (θ : S) : Prop where
  take : Fire ex l r4 θ
  before : l < r
  read : r ≤ i
  token : lock θ = lock σ
  owner : pid θ = pid σ
  prior : n < r
  last : Latest ex (pid σ) n r
  current : Current ex (pid σ) (sid σ) (key σ) (old σ) n
  grow : Ext (old σ) (tc σ)

include valid adm in
theorem snapshot (f : Fire ex i r17 σ) : ∃ l r n θ, Snapshot ex i σ l r n θ := by
  obtain ⟨h,inc⟩ := history valid adm f
  obtain ⟨l,r,θ,ρ,take,read,lr,ri,token,owner,hp,eq⟩ := h.1
  have event : Occ ex "IsIn" [cls (store ρ),cls (tuple ρ)] (time r) :=
    (read.firingAt valid).action r5.actions[0] (.head _)
  have st : cls (store ρ) = cls (store σ) := serverEq hp
  have et : cls (tuple ρ) = cls (tuple σ) := eq
  rw [st,et] at event
  obtain ⟨u,ins,lt,last⟩ := lookup adm (p := v σ "L_pid") (a := tuple σ)
    (f.sorted ⟨"L_pid",.msg⟩) (f.sorted ⟨"tuple",.msg⟩) event
  obtain ⟨n,rfl,current⟩ := server_origin valid h ins
  refine ⟨l,r,n,θ,take,lr,ri,token,owner,index_lt lt,?_,current,inc⟩
  intro j τ g same jr
  have written' : Written ex (v σ "L_pid") (value τ (v τ "tc")) (time j) := by
    have sameStore : cls (server (v τ "L_pid")) = cls (server (v σ "L_pid")) := serverEq same
    unfold Written
    rw [← sameStore]
    exact written g valid
  rcases last _ _ (value_built g) written' with older | equal | later
  · exact Nat.le_of_lt (index_lt older)
  · exact Nat.le_of_eq (index_eq equal)
  · exact (Std.ne_of_lt (Std.lt_trans (earlier jr) later) rfl).elim

end Yubikey.Counter
