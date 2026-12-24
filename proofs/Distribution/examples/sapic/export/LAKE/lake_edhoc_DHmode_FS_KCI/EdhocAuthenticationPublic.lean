import Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.EdhocAuthenticationDomains

namespace edhoc.Authentication.Domain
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
  | "Let_11111111111111111111111101" | "Let_1111111111111111111111111" | "Let_11111111111111111121111101" | "Let_1111111111111111112111111" | "State_1111111111111111111111111" | "State_1111111111111111112111111" => [(8,[])]
  | "Let_11111111111111111111111111" | "Let_11111111111111111121111111" => [(9,[])]
  | "State_111111111111111111111111" | "State_111111111111111111211111" | "State_111111111111111112111" | "State_1111111111111111121111" | "State_11111111111111111211111" | "State_111111111111111112111111" | "State_11111111111111111211112" | "State_111111111111111112111121" => [(7,[])]
  | "State_11111111111111111111111111" | "State_111111111111111111111111111" | "State_1111111111111111111111111111" => [(10,[])]
  | "State_11111111111111111121111111" | "State_111111111111111111211111111" | "State_1111111111111111112111111111" => [(11,[])]
  | "State_11111111111111111211" => [(6,[])]
  | _ => []

abbrev All {α : Type} (f : α → Prop) (xs : List α) := xs.foldr (fun x next => f x ∧ next) True
def state (ex : Exe) (f : GFact FV PV E) := All (fun (i,p) => Good ex (field i f) p) (paths f.name)
abbrev Preserves (ex : Exe) (r : Rule) := ∀ i σ, Fire ex i r σ → All (state ex) (r.inst E σ).premises →
  All (state ex) (r.inst E σ).conclusions

private theorem staticAt {ex i r σ} (valid : Valid ex) (fire : Fire ex i r σ) (s : String) (n : Nat)
    (which : (s,n) ∈ allocations) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (held : Carries (fv s) (p.inst E σ) (Q (F σ s)))
    (unmarked : markedNames.contains ((ruleAt n).conclusions.map Fact.name) = false) : DHObservation.Public (view (selected ex) (Q (F σ s))) := by
  rw [scalarObservation valid fire s n which p mem held,unmarked]
  exact DHObservation.atomPublic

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

private theorem protocol {ex : Exe} (valid : Valid ex) (r : Rule) (incl : r ∈ deep.rules) : Preserves ex r := by
  by_cases on : needed r = true
  · have member := List.mem_filter.mpr ⟨incl,on⟩
    change r ∈ [ruleAt 7,ruleAt 25,ruleAt 26,ruleAt 27,ruleAt 28,ruleAt 29,ruleAt 30,ruleAt 31,ruleAt 32,ruleAt 34,ruleAt 35,ruleAt 41,ruleAt 42,ruleAt 43,ruleAt 44,ruleAt 45,ruleAt 46,ruleAt 47,ruleAt 48,ruleAt 50,ruleAt 51,ruleAt 55,ruleAt 56,ruleAt 57,ruleAt 58,ruleAt 59,ruleAt 60,ruleAt 61,ruleAt 74,ruleAt 75,ruleAt 91,ruleAt 97,ruleAt 102,ruleAt 108] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals intro i σ fire pre
    · exact ⟨trivial,⟨(DHObservation.pairPublic basePublic (DHObservation.pairPublic basePublic (DHObservation.pairPublic (sharePublic _ _) (sharePublic _ _)))),trivial⟩,trivial⟩
    · exact ⟨trivial,⟨(DHObservation.pairPublic DHObservation.zeroPublic (DHObservation.pairPublic (sharePublic _ _) (DHObservation.pairPublic DHObservation.zeroPublic DHObservation.zeroPublic))),trivial⟩,trivial⟩
    · exact ⟨⟨(fun p => pre.2.1.1 (true::true::false::p)),trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨trivial,⟨(DHObservation.pairPublic pre.1.1 (DHObservation.pairPublic (DHObservation.pairPublic basePublic (DHObservation.pairPublic DHObservation.zeroPublic DHObservation.zeroPublic)) DHObservation.zeroPublic)),trivial⟩,trivial⟩
    · exact ⟨trivial,⟨(DHObservation.pairPublic DHObservation.zeroPublic (DHObservation.pairPublic (sharePublic _ _) (DHObservation.pairPublic DHObservation.zeroPublic DHObservation.zeroPublic))),trivial⟩,trivial⟩
    · exact ⟨⟨(fun p => pre.2.1.1 (true::true::false::p)),trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨trivial,⟨(DHObservation.pairPublic pre.1.1 (DHObservation.pairPublic (DHObservation.pairPublic (sharePublic _ _) (DHObservation.pairPublic (DHObservation.pairPublic DHObservation.zeroPublic (DHObservation.pairPublic (sharePublic _ _) DHObservation.zeroPublic)) DHObservation.zeroPublic)) DHObservation.zeroPublic)),trivial⟩,trivial⟩
    · exact ⟨⟨(fun p => pre.2.1.1 (true::true::false::p)),trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨trivial,⟨(DHObservation.pairPublic pre.1.1 (DHObservation.pairPublic (sharePublic _ _) (DHObservation.pairPublic DHObservation.zeroPublic (DHObservation.pairPublic (sharePublic _ _) (DHObservation.pairPublic (DHObservation.pairPublic DHObservation.zeroPublic (DHObservation.pairPublic (sharePublic _ _) DHObservation.zeroPublic)) DHObservation.zeroPublic))))),trivial⟩,trivial⟩
    · exact ⟨⟨pre.1.1,trivial⟩,trivial⟩
    · exact ⟨trivial,⟨(DHObservation.pairPublic pre.1.1 (DHObservation.pairPublic (sharePublic _ _) (DHObservation.pairPublic DHObservation.zeroPublic (DHObservation.pairPublic basePublic (DHObservation.pairPublic DHObservation.zeroPublic DHObservation.zeroPublic))))),trivial⟩,trivial⟩
    · exact ⟨trivial,⟨(staticAt valid fire "skR.1" 3 (by decide) (arg0 91) (.head _) rfl rfl),trivial⟩,trivial⟩
    · exact ⟨trivial,⟨(staticAt valid fire "kR.1" 6 (by decide) (arg0 97) (.head _) rfl rfl),trivial⟩,trivial⟩
    · exact ⟨trivial,⟨(staticAt valid fire "skI.1" 4 (by decide) (arg0 102) (.head _) rfl rfl),trivial⟩,trivial⟩
    · exact ⟨trivial,⟨(staticAt valid fire "kI.1" 5 (by decide) (arg0 108) (.head _) rfl rfl),trivial⟩,trivial⟩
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
    · exact protocol valid r prot
    change r ∈ [outRule,inRule,freshKRule,pubKRule] ++ [ruleAt 114,ruleAt 115,ruleAt 116,ruleAt 117,ruleAt 118,ruleAt 119,ruleAt 120,ruleAt 121,ruleAt 122,ruleAt 123,ruleAt 124,ruleAt 125,ruleAt 126] ++ [ruleAt 127,ruleAt 128,ruleAt 129,ruleAt 130,ruleAt 131,ruleAt 132] at ded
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
          rw [value]; exact ⟨⟨DHObservation.zeroPublic,trivial⟩,trivial⟩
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
end edhoc.Authentication.Domain
