import Distribution.examples.sapic.export.LAKE.lake_edhoc_DHmode_FS_KCI.EdhocAuthenticationAlgebra

namespace edhoc.Authentication
open Tamarin.Semantics CausalPredecessor
open Classical
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

abbrev cred (resp : Bool) := fv (if resp then "skR.1" else "skI.1")
abbrev allocationNo (resp : Bool) := if resp then 3 else 4
abbrev honestNo (resp : Bool) := if resp then 10 else 11
abbrev compromiseNo (resp : Bool) := if resp then 90 else 101
abbrev leakNo (resp : Bool) := if resp then 91 else 102
abbrev roleName (resp : Bool) := if resp then "Resp" else "Init"
def locals := deep.rules.flatMap Rule.conclusions |>.filter fun f => !(["In","Out","K","Fr"] : List String).contains f.name
def views (v : Var) : List TermProjection :=
  locals.filterMap fun f => (f.args.idxOf? (.var v)).map (fun n => ⟨f.name,f.persistent,[.arg n]⟩)
abbrev origins (n : Nat) := [(ruleAt n,conc0 n)]
abbrev alg := KeyExpr.classAlgebra FV PV E
abbrev Carries (v : Var) (p : GFact FV PV E) (x : C) := StateProvenance.key alg (views v) p = some [x]
abbrev Issued (ex : Exe) (resp : Bool) (q : C) := ∃ i σ, Fire ex i (ruleAt (allocationNo resp)) σ ∧ Q (σ (cred resp)) = q

theorem issued {ex i r σ} (resp : Bool) (valid : Valid ex) (fire : Fire ex i r σ) (p : Fact TheoryTerm)
    (mem : p ∈ r.premises) (q : C) (held : Carries (cred resp) (p.inst E σ) q) : Issued ex resp q := by
  obtain ⟨ep,found,τ,j,_,made,same⟩ := StateProvenance.originIn (T := deep) (views (cred resp)) (origins (allocationNo resp))
    (by cases resp <;> decide +kernel) valid fire p mem held
  obtain rfl := List.mem_singleton.mp found
  exact ⟨j,τ,made,by cases resp <;> exact (List.cons.inj (Option.some.inj same)).1⟩

abbrev Compromised (ex : Exe) (i : Nat) (q : C) := ∃ j, j < i ∧ ex.trace.actionOccursAt (row "Compromise" [q,Q (lit "Comp")]) (tick j)
theorem compromised_mono {ex i j q} (lt : i ≤ j) (h : Compromised ex i q) : Compromised ex j q := by
  obtain ⟨u,before,ev⟩ := h
  exact ⟨u,by omega,ev⟩

theorem leaked {ex i σ} (resp : Bool) (valid : Valid ex) (fire : Fire ex i (ruleAt (leakNo resp)) σ) :
    Compromised ex i (Q (pk (σ (cred resp)))) := by
  obtain ⟨ep,found,τ,j,before,made,same⟩ := fire.origin valid (arg0 (leakNo resp)) (by cases resp <;> exact .head _)
  have unique : deep.producers (arg0 (leakNo resp)).name = [(ruleAt (compromiseNo resp),conc0 (compromiseNo resp))] := by cases resp <;> rfl
  rw [unique] at found
  obtain rfl := List.mem_singleton.mp found
  have eq : Q (τ (cred resp)) = Q (σ (cred resp)) := by cases resp <;> first | exact congrArg (field 2) same | exact congrArg (field 3) same
  refine ⟨j,before,?_⟩
  rw [← pkCong eq]
  cases resp <;> exact (made.firingAt valid).action _ (.head _)

def publicCols (resp : Bool) : Exposure.Columns := [("K",[0]),("In",[0]),("Out",[0])] ++
  (locals.map fun f => (f.name,f.args.zipIdx.filterMap (fun (t,i) => if t == .var (cred resp) then none else some i))).eraseDups

def extra (resp : Bool) (r : Rule) (v : Var) :=
  Execution.otherAllocation (ruleAt (allocationNo resp)) (cred resp) r v ||
    (r.name == (ruleAt (leakNo resp)).name && v == cred resp)

theorem hidden {ex i r σ bound sk} (resp : Bool) (valid : Valid ex) (issue : Issued ex resp (Q sk))
    (quiet : ¬ Compromised ex bound (Q (pk sk))) (fire : Fire ex i r σ) (before : i ≤ bound)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (known : p.inst E σ = ⟨"K",true,[Q sk]⟩) : False := by
  obtain ⟨j,τ,made,key⟩ := issue
  obtain ⟨n,value⟩ := made.sorted (cred resp)
  change τ (cred resp) = .fresh n at value
  have clean : R.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by decide +kernel
  have ok : rules.all (Exposure.checkedUsing (publicCols resp) (extra resp)) = true := by cases resp <;> decide +kernel
  have safe := Exposure.safePremiseBefore (T := deep) (exposureOK n) (publicCols resp) (extra resp) ok valid (cutoff := bound) (by
    intro u rr ρ prior f member v x
    rcases Bool.or_eq_true_iff.mp x with other | reveal
    · exact Exposure.clear_of_separate_fresh (f.firingAt valid) v (Execution.otherAllocation_fresh other) n (fun eq =>
        f.otherAllocation_ne made valid clean (by cases resp <;> rfl) (slot := 1) (by cases resp <;> rfl)
          member other (eq.trans (congrArg Q value).symm))
    · obtain ⟨name,var⟩ := Bool.and_eq_true_iff.mp reveal
      obtain rfl := beq_iff_eq.mp var
      have unique : rules.filter (fun r => r.name == (ruleAt (leakNo resp)).name) = [ruleAt (leakNo resp)] := by cases resp <;> rfl
      obtain rfl := List.mem_singleton.mp (unique ▸ List.mem_filter.mpr ⟨member,name⟩)
      apply Exposure.clear_of_separate_fresh (f.firingAt valid) _ rfl n
      intro eq
      have matchKey := pkCong ((eq.trans (congrArg Q value).symm).trans key)
      exact quiet (compromised_mono (Nat.le_of_lt prior) (matchKey ▸ leaked resp valid f))) fire before p mem
  rw [known,← key,value] at safe
  have bit := congrFun (safe (Q (.fresh n)) (by simp [Exposure.select,publicCols])) []
  exact Bool.noConfusion ((decide_eq_true (rfl : n = n)).symm.trans bit)

theorem distinct {ex q} (valid : Valid ex) (r : Issued ex true q) (i : Issued ex false q) : False := by
  obtain ⟨u,σ,m,h⟩ := r
  obtain ⟨v,τ,n,k⟩ := i
  have eq := m.allocationConclusionNames n valid (by decide +kernel) (x := .var (cred true)) (y := .var (cred false))
    (.tail _ (.head _)) (.tail _ (.head _)) (h.trans k.symm)
  exact (by decide : ["State_11"] ≠ ["State_111"]) eq

def tagModel (s : String) : EquationModel FV PV Exposure.Bits :=
  ⟨fun _ => Exposure.clear,fun t => fun _ => decide (t = s.toUTF8),fun f xs => (Exposure.operation f).run xs⟩
theorem tagOK (s : String) : (tagModel s).Respects E := by
  intro e he σ
  repeat' first | exact (List.not_mem_nil he).elim | obtain rfl | he := List.mem_cons.mp he
  all_goals first | rfl | exact funext (fun p => (Bool.xor_assoc ..).symm) | exact funext (fun p => Bool.xor_comm ..) |
    exact funext (fun p => Bool.xor_self ..) | exact funext (fun p => Bool.xor_false ..)

theorem honest {ex t q} (resp : Bool) (valid : Valid ex)
    (event : ex.trace.actionOccursAt (row "Honnest" [q,Q (lit (roleName resp))]) t) :
    ∃ k : M, Q (pk k) = q ∧ Issued ex resp (Q k) := by
  obtain ⟨ep,found,σ,i,made,_,same⟩ := Execution.fired_of_action (T := deep) valid event
  change ep ∈ [(ruleAt 10,act0 10),(ruleAt 11,act0 11)] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl <;> cases resp
  all_goals first
    | exact ⟨_,congrArg (field 0) same,issued _ valid made _ (.head _) _ rfl⟩
    | have eq := congrArg (fun q => (tagModel "Init").onClass (tagOK "Init") (field 1 q) []) same
      exact Bool.noConfusion eq

end
end edhoc.Authentication
