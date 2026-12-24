import Distribution.examples.features.auto_sources.tamarin_repo.sapic.statVerifLeftRight.Shared.StatDeviceAlgebra

namespace StatVerif_Security_Device.Device
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {ex : X} {i j : Nat} {σ τ : S} {k x y s : C} (valid : Valid ex)

def Cell (ex : X) (s k : C) := ∃ i σ, Fire ex i R[4] σ ∧ q σ "s" = s ∧ q σ "sk" = k

/-- Track the cell and device key together through process splits, including
the persistent replication states for users and readers. -/
def cellViews : List TermProjection :=
  (R.flatMap Rule.conclusions).filterMap fun p => do
    let a ← p.args.idxOf? (.var ⟨"s",.msg⟩)
    let b ← p.args.idxOf? (.var ⟨"sk",.msg⟩)
    return ⟨p.name,p.persistent,[.arg a,.arg b]⟩

theorem cell_route : (T.protocolAndDeductionRules ++ [freshRule]).all
    (StateProvenance.check cellViews [(R[4],R[4].conclusions[0])]) = true := by decide +kernel

include valid in
theorem cell_origin {r} (f : Fire ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (held : StateProvenance.key (KeyExpr.classAlgebra FV PV E) cellViews (p.inst E σ) =
      some [s,k]) : Cell ex s k := by
  obtain ⟨ep,found,τ,j,_,step,key⟩ := StateProvenance.originIn (T := T) cellViews _
    cell_route valid f p mem held
  obtain rfl := List.mem_singleton.mp found
  change some [q τ "s",q τ "sk"] = some [s,k] at key
  simp only [Option.some.injEq,List.cons.injEq,and_true] at key
  exact ⟨j,τ,step,key⟩

include valid in
theorem Cell.key_allocated (c : Cell ex s k) :
    ∃ n, k = cls (.fresh n) ∧ ex.AllocatedWith "State_11" k := by
  obtain ⟨i,σ,f,_,rfl⟩ := c
  obtain ⟨j,τ,_,step,eq⟩ := prev valid f R[4].premises[0] (.head _) R[3] R[3].conclusions[0] rfl
  have same : q τ "sk" = q σ "sk" := (List.cons.inj eq).1
  obtain ⟨n,value⟩ := step.freshClass valid clean ⟨"sk",.msg⟩ (.tail _ (.head _))
  rw [← same]
  have used : row "Fr" [q τ "sk"] ∈ (R[3].inst E τ).premises := .tail _ (.head _)
  exact ⟨n,value,(step.allocatedWith_iff valid clean used _).mpr ⟨_,.head _,rfl⟩⟩

include valid in
theorem Cell.unique {s' : C} (a : Cell ex s k) (b : Cell ex s' k) : s = s' := by
  obtain ⟨i,σ,f,rfl,h⟩ := a
  obtain ⟨j,τ,g,rfl,h'⟩ := b
  exact cell_of_key valid f g (h.trans h'.symm)

def userRule (b : Bool) := if b then R[58] else R[57]
def fieldName (b : Bool) := if b then "rm" else "lm"
def userState (b : Bool) := if b then "State_11112111" else "State_1111211"
def Issued (ex : X) (b : Bool) (x k : C) :=
  ∃ i σ, Fire ex i (userRule b) σ ∧ q σ (fieldName b) = x ∧ q σ "sk" = k

include valid in
theorem Issued.fresh {b : Bool} (h : Issued ex b x k) :
    ∃ n, x = cls (.fresh n) ∧ ex.AllocatedWith (userState b) x := by
  obtain ⟨i,σ,f,rfl,_⟩ := h
  have prem : (⟨"Fr",false,[.var ⟨fieldName b,.msg⟩]⟩ : Fact TheoryTerm) ∈ (userRule b).premises :=
    by cases b <;> exact .tail _ (.head _)
  obtain ⟨n,value⟩ := f.freshClass valid clean _ prem
  have used : row "Fr" [q σ (fieldName b)] ∈ ((userRule b).inst E σ).premises :=
    List.mem_map_of_mem (f := Fact.inst E σ) prem
  refine ⟨n,value,(f.allocatedWith_iff valid clean used _).mpr ?_⟩
  cases b <;> exact ⟨_,.head _,rfl⟩

include valid in
theorem Issued.same {b c : Bool} {k' : C} (h : Issued ex b x k) (h' : Issued ex c x k') :
    b = c ∧ k = k' := by
  obtain ⟨i,σ,f,rfl,rfl⟩ := h
  obtain ⟨j,τ,g,eq,rfl⟩ := h'
  have same := f.sameAllocation g valid clean eq.symm
    (by cases b <;> exact .tail _ (.head _)) (by cases c <;> exact .tail _ (.head _))
  cases b <;> cases c
  all_goals have data := (List.cons.inj (congrArg GroundRuleInstance.conclusions same)).1
  · exact ⟨rfl,Option.some.inj (congrArg (fun z : F => z.args[2]?) data)⟩
  · have bad : "State_1111211" = "State_11112111" := congrArg Fact.name data
    contradiction
  · have bad : "State_11112111" = "State_1111211" := congrArg Fact.name data
    contradiction
  · exact ⟨rfl,Option.some.inj (congrArg (fun z : F => z.args[3]?) data)⟩

include valid in
theorem user (f : Fire ex i R[59] σ) (b : Bool) :
    Issued ex b (q σ (fieldName b)) (q σ "sk") := by
  obtain ⟨j,τ,_,g,eq⟩ := prev valid f R[59].premises[0] (.head _) R[58] R[58].conclusions[0] rfl
  have key : q τ "sk" = q σ "sk" := Option.some.inj (congrArg (·[3]?) eq)
  cases b with
  | true => exact ⟨j,τ,g,Option.some.inj (congrArg (·[1]?) eq),key⟩
  | false =>
    obtain ⟨k,ρ,_,step,e⟩ := prev valid g R[58].premises[0] (.head _) R[57] R[57].conclusions[0] rfl
    have lm : q ρ "lm" = q τ "lm" := Option.some.inj (congrArg (·[0]?) e)
    have sk : q ρ "sk" = q τ "sk" := Option.some.inj (congrArg (·[2]?) e)
    exact ⟨k,ρ,step,lm.trans (Option.some.inj (congrArg (·[0]?) eq)),sk.trans key⟩

end StatVerif_Security_Device.Device
