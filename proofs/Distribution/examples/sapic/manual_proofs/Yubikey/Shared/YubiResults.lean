import Distribution.examples.sapic.manual_proofs.Yubikey.Shared.YubiOrder

namespace Yubikey.Counter
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {ex : X} {t u : Rat} {p k a b : C}
    (valid : Valid ex) (adm : Admits ex)

include valid in
theorem login_origin (h : Occ ex "Login" [p,k,a] t) :
    ∃ i σ, Fire ex i r17 σ ∧ t = time i ∧ pid σ = p ∧ key σ = k ∧ tc σ = a := by
  obtain ⟨ep,found,σ,i,f,rfl,eq⟩ := Execution.fired_of_action (T := T) valid h
  change ep ∈ [(r17,r17.actions[eventPos])] at found
  obtain rfl := List.mem_singleton.mp found
  have data := congrArg (fun z : F => z.args) eq
  change [pid σ,key σ,tc σ] = [p,k,a] at data
  simp only [List.cons.injEq,and_true] at data
  exact ⟨i,σ,f,rfl,data⟩

include valid adm in
theorem ordered (x : Occ ex "Login" [p,k,a] t) (y : Occ ex "Login" [p,k,b] u) :
    (t < u ∧ Ext a b) ∨ (u < t ∧ Ext b a) ∨ (t = u ∧ a = b) := by
  obtain ⟨i,σ,f,rfl,rfl,rfl,rfl⟩ := login_origin valid x
  obtain ⟨j,τ,g,rfl,hp,_,rfl⟩ := login_origin valid y
  rcases Nat.lt_trichotomy i j with ij | eq | ji
  · exact Or.inl ⟨earlier ij,increasing valid adm f g hp.symm ij⟩
  · subst j
    exact Or.inr (Or.inr ⟨rfl,congrArg Fields.t (same_login f g)⟩)
  · exact Or.inr (Or.inl ⟨earlier ji,increasing valid adm g f hp ji⟩)

include valid adm in
theorem unique (x : Occ ex "Login" [p,k,a] t) (y : Occ ex "Login" [p,k,a] u) : t = u := by
  rcases ordered valid adm x y with ⟨_,bad⟩ | ⟨_,bad⟩ | ⟨eq,_⟩
  · exact bad.irrefl.elim
  · exact bad.irrefl.elim
  · exact eq

theorem Ext.witness {x y : M} (h : Ext (cls x) (cls y)) :
    ∃ z : M, z.Built T.sig ∧ EqE E (plus x z) y := by
  obtain ⟨a,z,_,hz,eq,same⟩ := h
  exact ⟨z,hz,(EqE.cong "union" [] [z] (Msg.cls_eq_iff.mp eq.symm)).trans (Msg.cls_eq_iff.mp same)⟩

include valid adm in
theorem invalidates (x : Occ ex "Login" [p,k,a] t) (y : Occ ex "Login" [p,k,b] u)
    (lt : Ext a b) : t < u := by
  rcases ordered valid adm x y with ⟨h,_⟩ | ⟨_,bad⟩ | ⟨_,rfl⟩
  · exact h
  · exact (lt.trans bad).irrefl.elim
  · exact lt.irrefl.elim

end Yubikey.Counter
