import External.securedrop.Executability.Mailbox

namespace SecureDrop.QuerySessions
open Tamarin.Semantics GroundExecution Exposure CipherFields
open SourceKeys (col)
set_option maxHeartbeats 1500000

inductive Role where | source | journalist
def Role.query : Role → Rule | .source => R[30] | .journalist => R[33]
def Role.slot : Role → Nat | .source => 2 | .journalist => 1
abbrev sessionVar : Var := ⟨"sess",.fresh⟩
private theorem freshSlot (k : Role) : k.query.premises[k.slot]? = some (Execution.freshSlot sessionVar) := by cases k <;> rfl
private def other (k : Role) := Execution.otherByActions k.query sessionVar
private theorem checked (k : Role) : rules.all (ProjectionFlow.check PrivateKeys.ops MessageProtection.columns (other k)) = true := by
  cases k <;> decide +kernel

theorem privateSession {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (k : Role) {j τ} (issue : Execution.Fired T ex j k.query τ) : ¬ Mailbox.Known ex (cls (fr τ "sess")) := by
  rintro ⟨t,known⟩
  obtain ⟨n,value⟩ := (show ∃ n, fr τ "sess" = .fresh n from issue.sorted sessionVar)
  obtain ⟨ep,he,ρ,u,fire,_,fields⟩ := Execution.fired_of_action valid known
  change ep ∈ [(rules[42],rules[42].actions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have safe := ProjectionFlow.safeBefore (PrivateKeys.laws n) MessageProtection.columns (other k) (checked k) valid
    (cutoff := u) (by
      intro i r σ _ current member v distinct
      have sort : v.sort = .fresh := by
        simp only [other,Execution.otherByActions,Bool.and_eq_true,beq_iff_eq] at distinct
        exact distinct.1.1
      have typed := current.sorted v
      rw [sort] at typed
      obtain ⟨m,raw⟩ := typed
      change (ProjectionFlow.algebra PrivateKeys.ops (PrivateKeys.atoms n)).eval (σ v) = clear
      rw [raw]
      funext path
      apply decide_eq_false
      rintro rfl
      exact current.otherByActions_ne issue valid (by decide +kernel) (by cases k <;> rfl)
        (freshSlot k) member distinct (congrArg cls (raw.trans value.symm))) fire (Nat.le_refl _) rules[42].premises[0] (List.getElem_mem ..)
  have off := safe (cls (msg ρ "x")) (List.mem_singleton_self _)
  have eq : cls (msg ρ "x") = cls (fr τ "sess") := Option.some.inj (col fields 0)
  rw [eq,value] at off
  have bit := congrFun off []
  change decide (n = n) = false at bit
  simp at bit

def Role.response : Role → Rule | .source => R[31] | .journalist => R[34]
theorem responsePrivate {ex : PrivateKeys.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (k : Role) {i σ} (answer : Execution.Fired T ex i k.response σ) : ¬ Mailbox.Known ex (cls (fr σ "sess")) := by
  cases k
  · obtain ⟨ep,he,τ,j,_,query,eq⟩ := answer.origin valid R[31].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[30],R[30].conclusions[1])] at he
    obtain rfl := List.mem_singleton.mp he
    have same : cls (fr τ "sess") = cls (fr σ "sess") := Option.some.inj (col eq 2)
    exact same ▸ privateSession valid .source query
  · obtain ⟨ep,he,τ,j,_,query,eq⟩ := answer.origin valid R[34].premises[0] (List.getElem_mem ..)
    change ep ∈ [(R[33],R[33].conclusions[1])] at he
    obtain rfl := List.mem_singleton.mp he
    have same : cls (fr τ "sess") = cls (fr σ "sess") := Option.some.inj (col eq 2)
    exact same ▸ privateSession valid .journalist query

end SecureDrop.QuerySessions
