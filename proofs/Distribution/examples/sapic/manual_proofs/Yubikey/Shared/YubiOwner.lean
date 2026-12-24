import Distribution.examples.sapic.manual_proofs.Yubikey.Shared.YubiResults

namespace Yubikey.Counter
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- A key is tied to the unique state transition that assigns the public
identifier. The same transition is an ancestor of registration and presses. -/
def Owner (ex : X) (p k : C) := ∃ i σ, Fire ex i r26 σ ∧ pid σ = p ∧ key σ = k

def registration : String := r25.conclusions[0].name

def Owned (ex : X) (k : C) := ∃ n : FV, k = cls (.fresh n) ∧ ex.AllocatedWith registration k

variable {ex : X} {p p' k s : C} {i j : Nat} {σ τ : S} (valid : Valid ex)
include valid

theorem Owner.registered (h : Owner ex p k) : Owned ex k := by
  obtain ⟨i,σ,f,_,rfl⟩ := h
  obtain ⟨j,τ,_,g,eq⟩ := prev valid f r26.premises[0] (.head _) r25 r25.conclusions[0] rfl
  have same : key τ = key σ := (List.cons.inj eq).1
  obtain ⟨n,value⟩ := g.freshClass valid clean ⟨"k",.msg⟩ (.tail _ (.head _))
  rw [← same]
  have used : row "Fr" [key τ] ∈ (r25.inst E τ).premises := .tail _ (.head _)
  exact ⟨n,value,(g.allocatedWith_iff valid clean used _).mpr ⟨_,.head _,rfl⟩⟩

theorem Owner.unique (a : Owner ex p k) (b : Owner ex p' k) : p = p' := by
  obtain ⟨i,σ,f,rfl,rfl⟩ := a
  obtain ⟨j,τ,g,rfl,h⟩ := b
  have single : Once ex r25.conclusions[0] (key σ) := by
    refine LinearStages.transfer (T := T) valid (LinearStages.fresh (T := T) valid clean (key σ)) ?_
    intro ep found i ρ step held
    change ep ∈ [(r25,r25.conclusions[0])] at found
    obtain rfl := List.mem_singleton.mp found
    exact ⟨by decide +kernel,r25.premises[1],.tail _ (.head _),rfl,rfl,
      congrArg (fun z => [z]) (Option.some.inj held)⟩
  have ij := LinearStages.unique single f g (p := r26.premises[0]) (q := r26.premises[0])
    (.head _) (.head _) rfl rfl rfl rfl rfl (congrArg some h)
  subst j
  have data := (List.cons.inj (congrArg GroundRuleInstance.conclusions (f.same.symm.trans g.same))).1
  exact Option.some.inj (congrArg (fun z : F => z.args[0]?) data)

theorem initial_owner (h : Initial ex p s k i) : Owner ex p k := by
  obtain ⟨σ,f,rfl,_,rfl⟩ := h
  obtain ⟨j,τ,_,g,eq⟩ := prev valid f r28.premises[0] (.head _) r27 r27.conclusions[0] rfl
  obtain ⟨n,ρ,_,step,d⟩ := prev valid g r27.premises[0] (.head _) r26 r26.conclusions[0] rfl
  have hp : pid ρ = pid τ := Option.some.inj (congrArg (·[0]?) d)
  have hk : key ρ = key τ := Option.some.inj (congrArg (·[1]?) d)
  exact ⟨n,ρ,step,hp.trans (Option.some.inj (congrArg (·[0]?) eq)),
    hk.trans (Option.some.inj (congrArg (·[1]?) eq))⟩

omit valid in
def deviceViews : List TermProjection :=
  ((T.rules.dropWhile (·.name != r26.name)).flatMap Rule.conclusions).filterMap fun p => do
    let a ← p.args.idxOf? (.var ⟨"L_pid",.msg⟩)
    let b ← p.args.idxOf? (.var ⟨"k",.msg⟩)
    return ⟨p.name,p.persistent,[.arg a,.arg b]⟩

omit valid in
theorem device_route : (T.protocolAndDeductionRules ++ [freshRule]).all
    (StateProvenance.check deviceViews [(r26,r26.conclusions[0])]) = true := by decide +kernel

theorem device_owner {r} (f : Fire ex i r σ) (a : Fact TheoryTerm) (mem : a ∈ r.premises)
    (held : StateProvenance.key (KeyExpr.classAlgebra FV PV E) deviceViews (a.inst E σ) =
      some [p,k]) : Owner ex p k := by
  obtain ⟨ep,found,τ,j,_,step,data⟩ := StateProvenance.originIn (T := T) deviceViews _
    device_route valid f a mem held
  obtain rfl := List.mem_singleton.mp found
  change some [pid τ,key τ] = some [p,k] at data
  simp only [Option.some.injEq,List.cons.injEq,and_true] at data
  exact ⟨j,τ,step,data⟩

theorem independent {r} (f : Fire ex i r σ) (a : Var)
    (has : (⟨"Fr",false,[.var a]⟩ : Fact TheoryTerm) ∈ r.premises)
    (sep : r.conclusions.all (·.name != registration) = true) :
    ∃ n, cls (σ a) = cls (.fresh n) ∧ ¬ Owned ex (cls (.fresh n)) := by
  obtain ⟨n,eq⟩ := f.freshClass valid clean a has
  change cls (σ a) = cls (.fresh n) at eq
  refine ⟨n,eq,?_⟩
  rintro ⟨_,_,alloc⟩
  have used : row "Fr" [cls (σ a)] ∈ (r.inst E σ).premises :=
    List.mem_map_of_mem (f := Fact.inst E σ) has
  rw [eq] at used
  obtain ⟨c,hc,hn⟩ := (f.allocatedWith_iff valid clean used _).mp alloc
  exact bne_iff_ne.mp (List.all_eq_true.mp sep c hc) hn

theorem Owner.idFresh (a : Owner ex p k) : ∃ n, p = cls (.fresh n) ∧ ¬ Owned ex (cls (.fresh n)) := by
  obtain ⟨i,σ,f,rfl,_⟩ := a
  exact independent valid f ⟨"L_pid",.msg⟩ (.tail _ (.head _)) (by decide)

end Yubikey.Counter
