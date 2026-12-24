import Distribution.examples.sapic.manual_proofs.Yubikey.Shared.YubiManualUnlock
import Distribution.examples.sapic.manual_proofs.Yubikey.Shared.YubiSnapshot

namespace Yubikey.Counter
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {ex : X} {i j : Nat} {σ τ : S} (valid : Valid ex) (adm : Admits ex)
include valid adm

/-- Following the chain of server writes terminates at the registration
of the same identifier, key, and secret identifier. -/
theorem registered (g : Fire ex j r17 τ) :
    ∃ n, n < j ∧ Initial ex (pid τ) (sid τ) (key τ) n := by
  induction j using Nat.strongRecOn generalizing τ with
  | ind j ih =>
    obtain ⟨l,r,n,θ,s⟩ := snapshot valid adm g
    have nj := Nat.lt_of_lt_of_le s.prior s.read
    rcases s.current with init | ⟨υ,u,hp,hs,hk,_⟩
    · exact ⟨n,nj,init⟩
    obtain ⟨m,ρ,mn,f,d⟩ := update_login valid u
    have mj := Nat.lt_trans mn nj
    obtain ⟨z,lt,init⟩ := ih m mj f
    have p : pid ρ = pid τ := (congrArg Fields.p d).trans hp
    have a : sid ρ = sid τ := (congrArg Fields.s d).trans hs
    have k : key ρ = key τ := (congrArg Fields.k d).trans hk
    rw [p,a,k] at init
    exact ⟨z,Nat.lt_trans lt mj,init⟩

/-- Releasing the earlier lock requires a write by its unique login. -/
theorem flush {l r n θ m u z ρ} (f : Fire ex i r17 σ)
    (a : Snapshot ex i σ l r n θ) (b : Snapshot ex j τ m u z ρ)
    (same : pid σ = pid τ) (lt : l < m) :
    ∃ w υ, Fire ex w r18 υ ∧ i < w ∧ w < m ∧ data υ = data σ := by
  obtain ⟨w,υ,g,wm,h⟩ := before_next valid adm a.take b.take lt
    (a.owner.trans (same.trans b.owner.symm))
  obtain ⟨k,φ,kw,prior,d⟩ := update_login valid g
  have eq : lock φ = lock σ := (congrArg Fields.l d).trans (h.trans a.token)
  obtain rfl := login_unique valid prior f eq
  exact ⟨w,υ,g,kw,wm,d.symm.trans (same_login prior f)⟩

theorem between {m u z ρ} (f : Fire ex i r17 σ) (g : Fire ex j r17 τ)
    (b : Snapshot ex j τ m u z ρ) (same : pid σ = pid τ) (ij : i < j) :
    ∃ w υ, Fire ex w r18 υ ∧ i < w ∧ w ≤ z ∧ data υ = data σ := by
  obtain ⟨l,r,n,θ,a⟩ := snapshot valid adm f
  rcases Nat.lt_trichotomy l m with lt | eq | gt
  · obtain ⟨w,υ,h,iw,wm,d⟩ := flush valid adm f a b same lt
    exact ⟨w,υ,h,iw,b.last w υ h ((congrArg Fields.p d).trans same)
      (Nat.lt_trans wm b.before),d⟩
  · subst m
    have inst := a.take.same.symm.trans b.take.same
    have rowEq := (List.cons.inj (congrArg GroundRuleInstance.conclusions inst)).1
    have token : lock θ = lock ρ := Option.some.inj (congrArg (fun z : F => z.args[0]?) rowEq)
    exact (Nat.ne_of_lt ij (login_unique valid f g
      (a.token.symm.trans (token.trans b.token)))).elim
  · obtain ⟨w,υ,_,jw,wl,_⟩ := flush valid adm g b a same.symm gt
    have li := Nat.lt_of_lt_of_le a.before a.read
    omega

/-- Earlier logins are reflected in the latest server record read by the
later login. Every update extends its predecessor by a nonempty multiset. -/
theorem increasing (f : Fire ex i r17 σ) (g : Fire ex j r17 τ)
    (same : pid σ = pid τ) (ij : i < j) : Ext (tc σ) (tc τ) := by
  induction j using Nat.strongRecOn generalizing τ with
  | ind j ih =>
    obtain ⟨l,r,n,θ,b⟩ := snapshot valid adm g
    obtain ⟨w,υ,h,iw,wn,d⟩ := between valid adm f g b same ij
    have inj := Nat.lt_of_lt_of_le b.prior b.read
    rcases b.current with ⟨φ,start,hp,_,_⟩ | ⟨φ,u,hp,_,_,ht⟩
    · obtain ⟨z,zi,ξ,base,eq,_,_⟩ := registered valid adm f
      have := init_unique valid base start (eq.trans (same.trans hp.symm))
      omega
    obtain ⟨m,ξ,mn,k,dk⟩ := update_login valid u
    have p : pid ξ = pid τ := (congrArg Fields.p dk).trans hp
    have t : tc ξ = old τ := (congrArg Fields.t dk).trans ht
    have grow := b.grow
    rw [← t] at grow
    rcases Nat.lt_trichotomy i m with lt | eq | gt
    · exact (ih m (Nat.lt_trans mn inj) k (same.trans p.symm) lt).trans grow
    · subst m
      have eq : tc σ = tc ξ := congrArg Fields.t (same_login f k)
      rw [eq]
      exact grow
    · obtain ⟨a,c,z,μ,q⟩ := snapshot valid adm f
      obtain ⟨y,δ,s,_,yz,dy⟩ := between valid adm k f q (p.trans same.symm) gt
      have matchLock : lock δ = lock φ := congrArg Fields.l (dy.trans dk)
      have := write_unique valid s u matchLock
      have zi := Nat.lt_of_lt_of_le q.prior q.read
      omega

end Yubikey.Counter
