import Distribution.examples.sapic.manual_proofs.Yubikey.Shared.YubiAlgebra

namespace Yubikey.Counter
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {ex : X} {i j : Nat} {σ τ : S} (valid : Valid ex)
include valid

abbrev Once (ex : X) (p : Fact TheoryTerm) (k : C) :=
  LinearStages.Single (T := T) ex p.name (fun xs => xs[0]? = some k)

/-- Carry the first field through a single-producer, single-output state. -/
theorem transfer {p : Fact TheoryTerm} {k} (h : Once ex p k)
    (r : Rule) (a c : Fact TheoryTerm) (mem : a ∈ r.premises) (lin : a.persistent = false)
    (same : a.name = p.name) (one : T.producers c.name = [(r,c)])
    (bound : r.conclusions.countP (·.name == c.name) ≤ 1) (field : a.args[0]? = c.args[0]?) :
    Once ex c k := by
  apply LinearStages.transfer (T := T) valid h
  intro ep found i ρ step held
  rw [one] at found
  obtain rfl := List.mem_singleton.mp found
  refine ⟨bound,a,mem,lin,same,?_⟩
  change (c.inst E ρ).args[0]? = some k at held
  simp only [Fact.inst,List.getElem?_map,field] at held ⊢
  exact held

theorem once_lock (k : C) : Once ex r4.conclusions[0] k := by
  refine LinearStages.transfer (T := T) valid (LinearStages.fresh (T := T) valid clean k) ?_
  intro ep found i ρ step held
  change ep ∈ [(r4,r4.conclusions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  exact ⟨by decide +kernel,r4.premises[1],.tail _ (.head _),rfl,rfl,
    congrArg (fun z => [z]) (Option.some.inj held)⟩

theorem once_pid (k : C) : Once ex r26.conclusions[0] k := by
  refine LinearStages.transfer (T := T) valid (LinearStages.fresh (T := T) valid clean k) ?_
  intro ep found i ρ step held
  change ep ∈ [(r26,r26.conclusions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  exact ⟨by decide +kernel,r26.premises[1],.tail _ (.head _),rfl,rfl,
    congrArg (fun z => [z]) (Option.some.inj held)⟩

theorem once_login (k : C) : Once ex r16.conclusions[0] k := by
  have h := once_lock valid k
  have h := transfer valid h r5 r5.premises[0] r5.conclusions[0] (.head _) rfl rfl rfl (by decide) rfl
  have h := transfer valid h r7 r7.premises[0] r7.conclusions[0] (.head _) rfl rfl rfl (by decide) rfl
  have h := transfer valid h r9 r9.premises[0] r9.conclusions[0] (.head _) rfl rfl rfl (by decide) rfl
  have h := transfer valid h r11 r11.premises[0] r11.conclusions[0] (.head _) rfl rfl rfl (by decide) rfl
  have h := transfer valid h r12 r12.premises[0] r12.conclusions[0] (.head _) rfl rfl rfl (by decide) rfl
  have h := transfer valid h r14 r14.premises[0] r14.conclusions[0] (.head _) rfl rfl rfl (by decide) rfl
  have h := transfer valid h r16 r16.premises[0] r16.conclusions[0] (.head _) rfl rfl rfl (by decide) rfl
  exact h

theorem login_unique (a : Fire ex i r17 σ) (b : Fire ex j r17 τ) (h : lock σ = lock τ) : i = j :=
  LinearStages.unique (once_login valid (lock σ)) a b (p := r17.premises[0]) (q := r17.premises[0])
    (.head _) (.head _) rfl rfl rfl rfl rfl (congrArg some h.symm)

theorem write_unique (a : Fire ex i r18 σ) (b : Fire ex j r18 τ) (h : lock σ = lock τ) : i = j :=
  LinearStages.unique (transfer valid (once_login valid (lock σ))
    r17 r17.premises[0] r17.conclusions[0] (.head _) rfl rfl rfl (by decide) rfl)
    a b (p := r18.premises[0]) (q := r18.premises[0]) (.head _) (.head _) rfl rfl rfl rfl rfl
    (congrArg some h.symm)

theorem init_unique (a : Fire ex i r28 σ) (b : Fire ex j r28 τ) (h : pid σ = pid τ) : i = j :=
  LinearStages.unique (transfer valid (once_pid valid (pid σ))
    r27 r27.premises[0] r27.conclusions[0] (.head _) rfl rfl rfl (by decide) rfl)
    a b (p := r28.premises[0]) (q := r28.premises[0]) (.head _) (.head _) rfl rfl rfl rfl rfl
    (congrArg some h.symm)

end Yubikey.Counter
