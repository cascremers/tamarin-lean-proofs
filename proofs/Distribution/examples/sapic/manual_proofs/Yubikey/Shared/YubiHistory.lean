import Distribution.examples.sapic.manual_proofs.Yubikey.Shared.YubiLinear

namespace Yubikey.Counter
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {ex : X} {i j : Nat} {σ τ : S} (valid : Valid ex) (adm : Admits ex)

/-- Fields shared by the lookup and the subsequent login. -/
structure Fields where
  l : C
  p : C
  s : C
  k : C
  t : C
  entry : C

def data (σ : S) : Fields := ⟨lock σ,pid σ,sid σ,key σ,tc σ,cls (tuple σ)⟩
def old (σ : S) := q σ "otc"

def readFields (σ : S) := [lock σ,pid σ,key σ,q σ "nonce",q σ "npr",sid σ,tc σ,cls (tuple σ)]
def checkedFields (σ : S) :=
  [lock σ,pid σ,key σ,q σ "nonce",q σ "npr",old σ,sid σ,tc σ,cls (tuple σ)]

theorem match_read (eq : readFields σ = readFields τ) : data σ = data τ := by
  simp only [readFields,List.cons.injEq,and_true] at eq
  simp only [data,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.2.2.1,eq.2.2.2.2.2.2.1,eq.2.2.2.2.2.2.2]

theorem match_checked (eq : checkedFields σ = checkedFields τ) :
    data σ = data τ ∧ old σ = old τ := by
  simp only [checkedFields,List.cons.injEq,and_true] at eq
  exact ⟨match_read (by simp only [readFields,List.cons.injEq,and_true]
                        exact ⟨eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2.1,eq.2.2.2.2.2.2⟩),
    eq.2.2.2.2.2.1⟩

def Started (ex : X) (i : Nat) (d : Fields) : Prop :=
  ∃ l r θ ρ, Fire ex l r4 θ ∧ Fire ex r r5 ρ ∧ l < r ∧ r ≤ i ∧
    lock θ = d.l ∧ pid θ = d.p ∧ pid ρ = d.p ∧ cls (tuple ρ) = d.entry

def Matches (d : Fields) : Prop :=
  ∀ s k t : M, d.entry = cls (record s k t) → d.s = cls s ∧ d.k = cls k

def Passed (ex : X) (i : Nat) (d : Fields) (n : C) : Prop :=
  Started ex i d ∧ Matches d ∧ ∀ s k t : M, d.entry = cls (record s k t) → n = cls t

theorem Started.later {d} (h : Started ex j d) (lt : j < i) : Started ex i d := by
  obtain ⟨l,r,θ,ρ,f,g,a,b,rest⟩ := h
  exact ⟨l,r,θ,ρ,f,g,a,by omega,rest⟩

theorem Passed.later {d n} (h : Passed ex j d n) (lt : j < i) : Passed ex i d n :=
  ⟨h.1.later lt,h.2⟩

include valid adm in
theorem stage9 (f : Fire ex i r9 σ) : Started ex i (data σ) ∧ Matches (data σ) := by
  obtain ⟨j,τ,ji,g,eq⟩ := prev valid f r9.premises[0] (.head _) r7 r7.conclusions[0] rfl
  obtain ⟨r,ρ,rj,read,er⟩ := prev valid g r7.premises[0] (.head _) r5 r5.conclusions[0] rfl
  obtain ⟨l,θ,lr,take,el⟩ := prev valid read r5.premises[0] (.head _) r4 r4.conclusions[0] rfl
  have same : data τ = data σ := match_read eq
  have same' : data ρ = data σ := (match_read er).trans same
  have hl : lock θ = lock ρ := Option.some.inj (congrArg (·[0]?) el)
  have hp : pid θ = pid ρ := Option.some.inj (congrArg (·[1]?) el)
  constructor
  · rw [← same']
    exact ⟨l,r,θ,ρ,take,read,lr,by omega,hl,hp,rfl,rfl⟩
  · intro s k t hit
    have fstEq := pred adm (x := fst (tuple τ)) (y := v τ "secretid")
      (fstBuilt (g.sorted ⟨"tuple",.msg⟩)) (g.sorted ⟨"secretid",.msg⟩)
      ((g.firingAt valid).action r7.actions[0] (.head _))
    have sndEq := pred adm (x := fst (snd (tuple σ))) (y := v σ "k")
      (fstBuilt (sndBuilt (f.sorted ⟨"tuple",.msg⟩))) (f.sorted ⟨"k",.msg⟩)
      ((f.firingAt valid).action r9.actions[0] (.head _))
    have et : cls (tuple τ) = cls (record s k t) := (congrArg Fields.entry same).trans hit
    exact ⟨(congrArg Fields.s same).symm.trans (fstEq.symm.trans (proj1 et)),
      sndEq.symm.trans (proj1 (proj2 (x := tuple σ) hit))⟩

include valid adm in
theorem stage12 (f : Fire ex i r12 σ) : Passed ex i (data σ) (old σ) := by
  obtain ⟨j,τ,ji,g,eq⟩ := prev valid f r12.premises[0] (.head _) r11 r11.conclusions[0] rfl
  obtain ⟨r,ρ,rj,h,er⟩ := prev valid g r11.premises[0] (.head _) r9 r9.conclusions[0] rfl
  have same := (match_read er).trans (match_checked eq).1
  have prevStep := stage9 valid adm h
  rw [same] at prevStep
  refine ⟨prevStep.1.later (Nat.lt_trans rj ji),prevStep.2,?_⟩
  intro s k t hit
  have sndEq := pred adm (x := snd (snd (tuple σ))) (y := v σ "otc")
    (sndBuilt (sndBuilt (f.sorted ⟨"tuple",.msg⟩))) (f.sorted ⟨"otc",.msg⟩)
    ((f.firingAt valid).action r12.actions[0] (.head _))
  exact sndEq.symm.trans (proj2 (proj2 (x := tuple σ) hit))

include valid adm in
theorem history (f : Fire ex i r17 σ) : Passed ex i (data σ) (old σ) ∧ Ext (old σ) (tc σ) := by
  obtain ⟨j,τ,ji,g,eq⟩ := prev valid f r17.premises[0] (.head _) r16 r16.conclusions[0] rfl
  obtain ⟨r,ρ,rj,h,er⟩ := prev valid g r16.premises[0] (.head _) r14 r14.conclusions[0] rfl
  obtain ⟨l,θ,lr,u,el⟩ := prev valid h r14.premises[0] (.head _) r12 r12.conclusions[0] rfl
  obtain ⟨d,n⟩ := match_checked (σ := ρ) (τ := σ) (er.trans eq)
  have before := stage12 valid adm u
  rw [(match_checked el).1,(match_checked el).2,d,n] at before
  have inc : Ext (old ρ) (tc ρ) := smaller adm (x := v ρ "otc") (y := v ρ "tc")
    (h.sorted ⟨"otc",.msg⟩) (h.sorted ⟨"tc",.msg⟩)
    ((h.firingAt valid).action r14.actions[0] (.head _))
  have et : tc ρ = tc σ := congrArg Fields.t d
  rw [n,et] at inc
  exact ⟨before.later (by omega),inc⟩

end Yubikey.Counter
