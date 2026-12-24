import External.Shared.ProSeAKA.AgreementEvents
import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.AuthenticationResponse

namespace CP_5G_Prose_authentication_protocol.SubscriberAgreement
open Tamarin.Semantics CorpusLarge.Prose CorpusLarge.Prose.AgreementEvents
abbrev m := Variant.cp
abbrev T := m.theory
abbrev R := T.rules
abbrev E := m.equations
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem origin {i0 σ0} (f0 : Execution.Fired T ex i0 R[38] σ0) (clean : Uncompromised m ex σ0) :
    ∃ j τ, j < i0 ∧ Execution.Fired T ex j R[24] τ ∧ Identity m τ σ0 := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[38].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[30],R[30].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  have id : Identity m σ1 σ0 := ⟨Option.some.inj (col a1 4),Option.some.inj (col a1 1),Option.some.inj (col a1 0)⟩
  obtain ⟨j,τ,lt,send,h,_⟩ := AuthenticationResponse.sender valid f1 (id.transport clean)
  exact ⟨j,τ,Nat.lt_trans lt lt1,send,h.trans id⟩

include valid in
private theorem subscriber {i σ} (finish : Execution.Fired T ex i R[38] σ) (clean : ¬ Compromised m ex ((i+1 : Nat) : Rat)) :
    ∃ u, ex.trace.actionOccursAt (row "Running" [m.cls (fr σ "supi"),m.cls (fr σ "idHN"),m.cls (data "HN" "remote" "supi" (fr σ "supi"))]) u := by
  obtain ⟨_,τ,_,send,h⟩ := origin valid finish (quiet finish ((finish.firingAt valid).action R[38].actions[12] (List.getElem_mem ..)) clean)
  have run := (send.firingAt valid).action R[24].actions[4] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "Running" [m.cls (fr τ "supi"),m.cls (fr τ "idHN"),m.cls (data "HN" "remote" "supi" (fr τ "supi"))]) _ at run
  rw [h.sub,h.home,dataCong m "HN" "remote" "supi" h.sub] at run
  exact ⟨_,run⟩

include valid in
theorem weak {x y z : M} {t} (seen : ex.trace.actionOccursAt (row "Commit" [m.cls x,m.cls y,m.cls (message "HN" "remote" z)]) t) :
    (∃ w : M, w.Built T.sig ∧ ∃ u, ex.trace.actionOccursAt (row "Running" [m.cls y,m.cls x,m.cls w]) u) ∨ Compromised m ex t := by
  classical
  by_cases leak : Compromised m ex t
  · exact Or.inr leak
  obtain ⟨ep,he,i,σ,finish,rfl,args⟩ := capture (m := m) valid "HN" "remote" seen
  change ep ∈ [(R[38],R[38].actions[6]),(R[38],R[38].actions[7]),(R[38],R[38].actions[8]),(R[38],R[38].actions[9]),(R[38],R[38].actions[10])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  all_goals
    obtain ⟨u,run⟩ := subscriber valid finish leak
    have loc : m.cls (fr σ "idHN") = m.cls x := Option.some.inj (col args 0)
    have peer : m.cls (fr σ "supi") = m.cls y := Option.some.inj (col args 1)
    rw [loc,peer] at run
    exact Or.inl ⟨_,T.built_term (by intro h; contradiction) finish.sorted R[38].actions[7].args[2] (by decide +kernel),u,run⟩

include valid in
theorem supi {x y z : M} {t} (seen : ex.trace.actionOccursAt (row "Commit" [m.cls x,m.cls y,m.cls (data "HN" "remote" "supi" z)]) t) :
    (∃ u, ex.trace.actionOccursAt (row "Running" [m.cls y,m.cls x,m.cls (data "HN" "remote" "supi" z)]) u) ∨ Compromised m ex t := by
  classical
  by_cases leak : Compromised m ex t
  · exact Or.inr leak
  obtain ⟨ep,he,i,σ,finish,rfl,args⟩ := captureData (m := m) valid "HN" "remote" "supi" seen
  change ep ∈ [(R[38],R[38].actions[7])] at he
  obtain rfl := List.mem_singleton.mp he
  have loc : m.cls (fr σ "idHN") = m.cls x := Option.some.inj (col args 0)
  have peer : m.cls (fr σ "supi") = m.cls y := Option.some.inj (col args 1)
  have payload : m.cls (data "HN" "remote" "supi" (fr σ "supi")) = m.cls (data "HN" "remote" "supi" z) := Option.some.inj (col args 2)
  obtain ⟨u,run⟩ := subscriber valid finish leak
  rw [loc,peer,payload] at run
  exact Or.inl ⟨u,run⟩

end CP_5G_Prose_authentication_protocol.SubscriberAgreement
