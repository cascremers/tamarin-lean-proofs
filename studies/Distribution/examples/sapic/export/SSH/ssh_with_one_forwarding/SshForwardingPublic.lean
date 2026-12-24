import Distribution.examples.sapic.export.SSH.ssh_with_one_forwarding.SshForwardingAlgebra

namespace SSH.Forwarding.Channel
open Tamarin.Semantics
open DHObservation (View Public)
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev Good (ex : Exe) (q : C) (trail : List Bool) :=
  Public (fun p => view (selected ex) q (trail ++ p))

/-- The selected paths are exactly the public inputs needed to preserve the
network invariant. For a SAPIC decryption step, these paths follow the
plaintext without exporting the separately stored encryption key. -/
def paths (name : String) : List (Nat × List Bool) :=
  match name with
  | "In" | "K" | "Out" => [(0,[])]
  | "Let_1111111111211" | "Let_1111111111211111111111111101" => [(0,[false])]
  | "Let_111111111121111111111111111" => [(0,[false,false])]
  | "Message" => [(1,[false])]
  | "State_1111111111211" => [(5,[])]
  | "State_11111111112111" | "State_111111111121111" | "State_1111111111211111" | "State_11111111112111111" | "State_111111111121111111" | "State_1111111111211111111" | "State_11111111112111111111" | "State_111111111121111111111" => [(6,[])]
  | "State_11111111112111111111111111" => [(7,[false])]
  | "State_111111111121111111111111111" | "State_1111111111211111111111111111" | "State_11111111112111111111111111111" => [(11,[])]
  | _ => []

abbrev All {α : Type} (f : α → Prop) (xs : List α) := xs.foldr (fun x next => f x ∧ next) True
def state (ex : Exe) (f : GFact FV PV E) := All (fun (i,p) => Good ex (field i f) p) (paths f.name)
abbrev Preserves (ex : Exe) (r : Rule) := ∀ i σ, Fire ex i r σ → All (state ex) (r.inst E σ).premises →
  All (state ex) (r.inst E σ).conclusions

private theorem shareOK {ex i r σ} (f : Fire ex i r σ) (v : String) : Public (view (selected ex) (Q (share (F σ v)))) := by
  obtain ⟨n,value⟩ := f.sorted ⟨v,.fresh⟩
  change F σ v = .fresh n at value
  rw [value]; exact DHObservation.sharePublic _

private def needed (r : Rule) := r.conclusions.any (fun c => !(paths c.name).isEmpty)
private theorem unused {ex r} (h : needed r = false) : Preserves ex r := by
  intro i σ f pre
  change All (state ex) (r.conclusions.map (Fact.inst E σ))
  have clear : ∀ c ∈ r.conclusions, paths c.name = [] := by
    intro c hc
    have haveAll := List.any_eq_false.mp h
    cases eq : paths c.name with
    | nil => rfl
    | cons x xs => exact (haveAll c hc (by rw [eq]; rfl)).elim
  generalize r.conclusions = cs at clear ⊢
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    refine ⟨?_,ih (fun q hq => clear q (.tail _ hq))⟩
    change All _ (paths c.name)
    rw [clear c (.head _)]; trivial

private theorem protocol {ex : Exe} (r : Rule) (incl : r ∈ deep.rules) : Preserves ex r := by
  by_cases on : needed r = true
  · have member := List.mem_filter.mpr ⟨incl,on⟩
    change r ∈ [ruleAt 6,ruleAt 11,ruleAt 20,ruleAt 26,ruleAt 32,ruleAt 40,ruleAt 50,ruleAt 55,ruleAt 67,ruleAt 73,ruleAt 74,ruleAt 75,ruleAt 76,ruleAt 77,ruleAt 78,ruleAt 79,ruleAt 80,ruleAt 82,ruleAt 83,ruleAt 84,ruleAt 88,ruleAt 89,ruleAt 90,ruleAt 91,ruleAt 92,ruleAt 93,ruleAt 95,ruleAt 96] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals intro i σ fire pre
    · exact ⟨trivial,⟨DHObservation.zeroPublic,trivial⟩,trivial⟩
    · exact ⟨trivial,⟨DHObservation.zeroPublic,trivial⟩,trivial⟩
    · exact ⟨trivial,⟨(shareOK fire "a.1"),trivial⟩,trivial⟩
    · exact ⟨trivial,⟨(DHObservation.pairPublic DHObservation.namePublic DHObservation.zeroPublic),trivial⟩,trivial⟩
    · exact ⟨trivial,⟨(DHObservation.pairPublic DHObservation.namePublic (DHObservation.pairPublic DHObservation.namePublic DHObservation.zeroPublic)),trivial⟩,trivial⟩
    · exact ⟨trivial,⟨(DHObservation.pairPublic DHObservation.zeroPublic DHObservation.namePublic),trivial⟩,trivial⟩
    · exact ⟨trivial,⟨(DHObservation.pairPublic DHObservation.zeroPublic (DHObservation.pairPublic DHObservation.zeroPublic (shareOK fire "b.1"))),trivial⟩,trivial⟩
    · exact ⟨trivial,⟨DHObservation.namePublic,trivial⟩,trivial⟩
    · exact ⟨⟨DHObservation.zeroPublic,trivial⟩,trivial,trivial⟩
    · exact ⟨⟨pre.2.1.1,trivial⟩,trivial,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,⟨(shareOK fire "aR.1"),trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨trivial,⟨(DHObservation.pairPublic DHObservation.namePublic pre.1.1),trivial⟩,trivial⟩
    · exact ⟨trivial,⟨(DHObservation.pairPublic DHObservation.namePublic (DHObservation.pairPublic DHObservation.zeroPublic DHObservation.namePublic)),trivial⟩,trivial⟩
    · exact ⟨⟨(fun p => pre.2.1.1 (false::p)),trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨trivial,⟨(DHObservation.pairPublic DHObservation.namePublic (DHObservation.pairPublic DHObservation.namePublic pre.1.1)),trivial⟩,trivial⟩
  · exact unused (Bool.eq_false_iff.mpr on)

private theorem all_iff {α : Type} {f : α → Prop} (xs : List α) : All f xs ↔ ∀ x ∈ xs, f x := by
  induction xs with
  | nil => simp [All]
  | cons x xs ih => simp only [All,List.foldr_cons,List.mem_cons,forall_eq_or_imp]; exact and_congr_right (fun _ => ih)

private theorem appInst (f : FunctionSymbolName) (xs : List TheoryTerm) (σ : GS) :
    (Term.app f xs).inst σ = .app f (xs.map (Term.inst σ)) := by
  apply congrArg (Term.app f)
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons (x.inst σ)) ih

private theorem publicRule {ex : Exe} (f : FunSym) : Preserves ex (appKRule f) := by
  intro i σ _ pre
  let xs : List TheoryTerm := (List.range f.arity).map (fun i => .var (deductionArgVar i))
  change (Public (view (selected ex) (Q ((Term.app f.name xs).inst σ))) ∧ True) ∧ True
  rw [appInst]
  refine ⟨⟨applied _ _ _ ?_,trivial⟩,trivial⟩
  rintro _ mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  have state := (all_iff _).1 pre ((⟨"K",true,[x]⟩ : Fact TheoryTerm).inst E σ)
    (List.mem_map_of_mem (List.mem_map_of_mem (f := fun t => (⟨"K",true,[t]⟩ : Fact TheoryTerm)) hx))
  exact state.1

private theorem preserved {ex : Exe} (valid : Valid ex) (r : Rule) (incl : r ∈ rules) : Preserves ex r := by
  rcases List.mem_append.mp incl with ordinary | fresh
  · rcases List.mem_append.mp ordinary with prot | ded
    · exact protocol r prot
    change r ∈ [outRule,inRule,freshKRule,pubKRule] ++ [ruleAt 105,ruleAt 106,ruleAt 107,ruleAt 108,ruleAt 109,ruleAt 110,ruleAt 111,ruleAt 112,ruleAt 113,ruleAt 114,ruleAt 115,ruleAt 116,ruleAt 117] ++ [ruleAt 118,ruleAt 119,ruleAt 120,ruleAt 121,ruleAt 122,ruleAt 123] at ded
    rcases List.mem_append.mp ded with general | destruct
    · rcases List.mem_append.mp general with basic | app
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at basic
        rcases basic with rfl|rfl|rfl|rfl
        · exact fun _ _ _ pre => ⟨pre.1,trivial⟩
        · exact fun _ _ _ pre => ⟨pre.1,trivial⟩
        · intro _ σ fire _
          obtain ⟨n,value,sel⟩ := allocation valid fire ⟨"x",.fresh⟩ rfl (.head _)
          change F σ "x" = .fresh n at value
          change selected ex n = false at sel
          change (Public (view (selected ex) (Q (F σ "x"))) ∧ True) ∧ True
          rw [value]; change (Public (DHObservation.atom (selected ex n)) ∧ True) ∧ True
          rw [sel]; exact ⟨⟨DHObservation.atomPublic,trivial⟩,trivial⟩
        · intro _ σ fire _
          obtain ⟨s,value⟩ := fire.sorted ⟨"x",.pub⟩
          change σ ⟨"x",.pub⟩ = .pub s at value
          change (Public (view (selected ex) (Q (σ ⟨"x",.pub⟩))) ∧ True) ∧ True
          rw [value]; exact ⟨⟨DHObservation.namePublic,trivial⟩,trivial⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at app
        rcases app with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact publicRule deep.sig.funs[0]
        · exact publicRule deep.sig.funs[3]
        · exact publicRule deep.sig.funs[4]
        · exact publicRule deep.sig.funs[5]
        · exact publicRule deep.sig.funs[6]
        · exact publicRule deep.sig.funs[7]
        · exact publicRule deep.sig.funs[8]
        · exact publicRule deep.sig.funs[9]
        · exact publicRule deep.sig.funs[10]
        · exact publicRule deep.sig.funs[11]
        · exact publicRule deep.sig.funs[13]
        · exact publicRule deep.sig.funs[14]
        · exact publicRule deep.sig.funs[15]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at destruct
      rcases destruct with rfl|rfl|rfl|rfl|rfl|rfl
      all_goals intro _ σ _ pre
      all_goals first
        | exact ⟨⟨fun p => pre.1.1 (false::p),trivial⟩,trivial⟩
        | exact ⟨⟨fun p => pre.1.1 (true::p),trivial⟩,trivial⟩
        | exact ⟨pre.1,trivial⟩
        | exact ⟨⟨DHObservation.zeroPublic,trivial⟩,trivial⟩
  · obtain rfl := List.mem_singleton.mp fresh
    exact fun _ _ _ _ => ⟨trivial,trivial⟩

theorem premise {ex i r σ} (valid : Valid ex) (fire : Fire ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) :
    state ex (p.inst E σ) := by
  induction i using Nat.strongRecOn generalizing r σ p with
  | ind i ih =>
    obtain ⟨ep,found,τ,j,lt,made,same⟩ := fire.origin valid p mem
    obtain ⟨rr,hr,mem⟩ := List.mem_flatMap.mp found
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
    have pre : All (state ex) (rr.inst E τ).premises := (all_iff _).2 (by
      rintro q hq; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
      exact ih j lt made z hz)
    rw [← same]
    exact (all_iff _).1 (preserved valid rr hr j τ made pre) _ (List.mem_map_of_mem (List.mem_filter.mp hc).1)

end
end SSH.Forwarding.Channel
