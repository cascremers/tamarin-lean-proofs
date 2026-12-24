import External.Shared.ProSeAKA.AgreementEvents
import External.Shared.ProSeAKA.AuthenticationChallenge

namespace UP_5G_Prose_authentication_protocol.SubscriberAgreement
open Tamarin.Semantics CorpusLarge.Prose CorpusLarge.Prose.AgreementEvents
abbrev m := Variant.up
abbrev T := m.theory
abbrev R := T.rules
abbrev E := m.equations
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem origin {i0 σ0} (f0 : Execution.Fired T ex i0 R[26] σ0) (clean : Uncompromised m ex σ0) :
    ∃ j τ, j < i0 ∧ Execution.Fired T ex j R[21] τ ∧ Identity m τ σ0 ∧ m.cls ((R[21].actions[9].args[2]).inst τ) = m.cls (data "remote" "HN" "UP_PRUK" (v σ0 "UP_PRUK")) := by
  obtain ⟨ep,he,σ1,i1,lt1,f1,eq1⟩ := f0.origin valid R[26].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[24],R[24].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have a1 := congrArg (fun f : GFact FV PV E => f.args) eq1
  have id : Identity m σ1 σ0 := ⟨Option.some.inj (col a1 5),Option.some.inj (col a1 1),Option.some.inj (col a1 4)⟩
  obtain ⟨j,τ,lt,send,h,rand,_⟩ := AuthenticationChallenge.sender (m := .up) valid f1 (id.transport clean)
  refine ⟨j,τ,Nat.lt_trans lt lt1,send,h.trans id,?_⟩
  apply dataCong
  have stored := Option.some.inj (col a1 16)
  refine Eq.trans ?_ stored
  let cong2 {a b c d : M} (op : String) (ac : m.cls a = m.cls c) (bd : m.cls b = m.cls d) :
      m.cls (.app op [a,b]) = m.cls (.app op [c,d]) :=
    TamarinDyLean.cls_app_congr op [] [a,b] [c,d] (by simp only [List.map_cons,List.map_nil,List.cons.injEq]; exact ⟨ac,bd,trivial⟩)
  exact cong2 "KDF" (pairClassCong (cong2 "f3" h.key rand) (cong2 "f4" h.key rand))
    (pairClassCong rand (pairClassCong h.sub h.home))

include valid in
private theorem subscriber {i σ} (finish : Execution.Fired T ex i R[26] σ) (clean : ¬ Compromised m ex ((i+1 : Nat) : Rat)) :
    ∃ u, ex.trace.actionOccursAt (row "Running" [m.cls (fr σ "idHN"),m.cls (fr σ "supi"),m.cls (data "remote" "HN" "supi" (fr σ "supi"))]) u := by
  obtain ⟨_,τ,_,send,h,_⟩ := origin valid finish (quiet finish ((finish.firingAt valid).action R[26].actions[24] (List.getElem_mem ..)) clean)
  have run := (send.firingAt valid).action R[21].actions[11] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "Running" [m.cls (fr τ "idHN"),m.cls (fr τ "supi"),m.cls (data "remote" "HN" "supi" (fr τ "supi"))]) _ at run
  rw [h.home,h.sub,dataCong m "remote" "HN" "supi" h.sub] at run
  exact ⟨_,run⟩

include valid in
theorem weak {x y z : M} {t} (seen : ex.trace.actionOccursAt (row "Commit" [m.cls x,m.cls y,m.cls (message "remote" "HN" z)]) t) :
    (∃ w : M, w.Built T.sig ∧ ∃ u, ex.trace.actionOccursAt (row "Running" [m.cls y,m.cls x,m.cls w]) u) ∨ Compromised m ex t := by
  classical
  by_cases leak : Compromised m ex t
  · exact Or.inr leak
  obtain ⟨ep,he,i,σ,finish,rfl,args⟩ := capture (m := m) valid "remote" "HN" seen
  change ep ∈ [(R[26],R[26].actions[19]),(R[26],R[26].actions[20]),(R[26],R[26].actions[21]),(R[26],R[26].actions[22]),(R[26],R[26].actions[23])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  all_goals
    obtain ⟨u,run⟩ := subscriber valid finish leak
    have loc : m.cls (fr σ "supi") = m.cls x := Option.some.inj (col args 0)
    have peer : m.cls (fr σ "idHN") = m.cls y := Option.some.inj (col args 1)
    rw [loc,peer] at run
    exact Or.inl ⟨_,T.built_term (by intro h; contradiction) finish.sorted R[26].actions[20].args[2] (by decide +kernel),u,run⟩

include valid in
theorem supi {x y z : M} {t} (seen : ex.trace.actionOccursAt (row "Commit" [m.cls x,m.cls y,m.cls (data "remote" "HN" "supi" z)]) t) :
    (∃ u, ex.trace.actionOccursAt (row "Running" [m.cls y,m.cls x,m.cls (data "remote" "HN" "supi" z)]) u) ∨ Compromised m ex t := by
  classical
  by_cases leak : Compromised m ex t
  · exact Or.inr leak
  obtain ⟨ep,he,i,σ,finish,rfl,args⟩ := captureData (m := m) valid "remote" "HN" "supi" seen
  change ep ∈ [(R[26],R[26].actions[20])] at he
  obtain rfl := List.mem_singleton.mp he
  have loc : m.cls (fr σ "supi") = m.cls x := Option.some.inj (col args 0)
  have peer : m.cls (fr σ "idHN") = m.cls y := Option.some.inj (col args 1)
  have payload : m.cls (data "remote" "HN" "supi" (fr σ "supi")) = m.cls (data "remote" "HN" "supi" z) := Option.some.inj (col args 2)
  obtain ⟨u,run⟩ := subscriber valid finish leak
  rw [loc,peer,payload] at run
  exact Or.inl ⟨u,run⟩

include valid in
theorem key {x y z : M} {t} (seen : ex.trace.actionOccursAt (row "Commit" [m.cls x,m.cls y,m.cls (data "remote" "HN" "UP_PRUK" z)]) t) :
    (∃ u, ex.trace.actionOccursAt (row "Running" [m.cls y,m.cls x,m.cls (data "remote" "HN" "UP_PRUK" z)]) u) ∨ Compromised m ex t := by
  classical
  by_cases leak : Compromised m ex t
  · exact Or.inr leak
  obtain ⟨ep,he,i,σ,finish,rfl,args⟩ := captureData (m := m) valid "remote" "HN" "UP_PRUK" seen
  change ep ∈ [(R[26],R[26].actions[21])] at he
  obtain rfl := List.mem_singleton.mp he
  have loc : m.cls (fr σ "supi") = m.cls x := Option.some.inj (col args 0)
  have peer : m.cls (fr σ "idHN") = m.cls y := Option.some.inj (col args 1)
  have payload : m.cls (data "remote" "HN" "UP_PRUK" (v σ "UP_PRUK")) = m.cls (data "remote" "HN" "UP_PRUK" z) := Option.some.inj (col args 2)
  obtain ⟨_,τ,_,send,h,key⟩ := origin valid finish (quiet finish ((finish.firingAt valid).action R[26].actions[24] (List.getElem_mem ..)) leak)
  have run := (send.firingAt valid).action R[21].actions[9] (List.getElem_mem ..)
  change ex.trace.actionOccursAt (row "Running" [m.cls (fr τ "idHN"),m.cls (fr τ "supi"),m.cls (R[21].actions[9].args[2].inst τ)]) _ at run
  rw [h.home.trans peer,h.sub.trans loc,key.trans payload] at run
  exact Or.inl ⟨_,run⟩

end UP_5G_Prose_authentication_protocol.SubscriberAgreement
