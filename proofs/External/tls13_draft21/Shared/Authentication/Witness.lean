import External.tls13_draft21.Shared.Authentication.Agreement

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.Witness
open Tamarin.Semantics Marks Credentials

structure Layout (T : Theory) : Prop where
  agreement : Agreement.Layout T
  nonces : Conditions.types T "RNonces" 4 = true
  transcript : Conditions.types T "RTranscript" 4 = true

theorem sideEq {c d : Bool} (h : lit (side c) = lit (side d)) : c = d := by
  by_cases same : c = d
  · exact same
  · exact False.elim (different (a := side c) (b := side d)
      (by cases c <;> cases d <;> first | contradiction | decide) h)

variable {T : Theory} {ex : Exe} (layout : Layout T) (valid : Valid T ex)
include layout valid

theorem id {id a role x t} {name : String} (names : name = "RNonces" ∨ name = "RTranscript")
    (seen : ex.trace.actionOccursAt (row name [id,a,role,x]) t) :
    ∃ tid : M, tid.Built sig ∧ cls tid = id := by
  have supported : Conditions.types T name 4 = true := by
    rcases names with rfl | rfl
    · exact layout.nonces
    · exact layout.transcript
  obtain ⟨xs,built,eq⟩ := (theory T).action_arguments name 4 ok.natsyms supported
    ⟨ex,valid,rfl⟩ seen rfl
  exact ⟨xs 0,built 0,(Option.some.inj (col eq 0)).symm⟩

theorem unique {id a id' a' role x t u}
    (seen : ex.trace.actionOccursAt (row "RNonces" [id,a,role,x]) t)
    (other : ex.trace.actionOccursAt (row "RNonces" [id',a',role,x]) u) : t = u := by
  let ctx := layout.agreement.messages.conditions.traffic.secrets.cert.complete.identity.toLineage
  obtain ⟨i,rfl⟩ := Quotient.exists_rep id
  obtain ⟨j,rfl⟩ := Quotient.exists_rep id'
  obtain ⟨p,rfl⟩ := Quotient.exists_rep a
  obtain ⟨q,rfl⟩ := Quotient.exists_rep a'
  obtain ⟨s,rfl⟩ := Quotient.exists_rep role
  obtain ⟨n,rfl⟩ := Quotient.exists_rep x
  have tr : IsTrace sig (theory T).protocolAndDeductionRules ex.trace := ⟨ex,valid,rfl⟩
  have eq := (sameNonces (T := T) ctx.nonces tr (tid := i) (tid2 := j)
    (actor := p) (actor2 := q) (role := s) (nonces := n) seen other).1
  refine IndexedBudget.uniqueTime (T := theory T) _ _ ctx.registered ctx.clean tr
    (cls i) rfl ?_ seen other
  exact congrArg some eq.symm

#tamarin_check_axioms id
#tamarin_check_axioms unique
end TLS13Draft21.Witness
