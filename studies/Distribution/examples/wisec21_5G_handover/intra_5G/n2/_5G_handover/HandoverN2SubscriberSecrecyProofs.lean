import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.TraceTheory
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2Subscriber

namespace «5G_n2_handover»
open Tamarin.Semantics Seaf Subscriber
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem tagParts {s t : String} {x y : M} (h : cls (tag s x) = cls (tag t y)) :
    s.toUTF8 = t.toUTF8 ∧ cls x = cls y := by
  have p := pairClassParts (by decide +kernel) (by decide +kernel) h
  have sigOK : TamarinDyLean.SigOK T.sig := TamarinDyLean.SigOK.of_fragment
    SeafModel.bytes_disjoint SeafModel.confluent (TamarinDyLean.parts_of_report SeafModel.fragment).1
  exact ⟨Term.pub.inj (TamarinDyLean.freeMessage_injective sigOK (by decide) rfl rfl p.1),p.2⟩

/-- Only the core network completing context release emits this secrecy claim. -/
private theorem subscriberEmitter {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {p : M} {t : Rat} (seen : ex.trace.actionOccursAt (row "Secret" [cls (tag "SUPI" p)]) t) :
    ∃ σ i, Execution.Fired T ex i R[43] σ ∧ t = ((i+1 : Nat) : Rat) ∧ cls (σ supi) = cls p := by
  obtain ⟨ep,mem,σ,i,fired,time,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[23],R[23].actions[11]),(R[24],R[24].actions[12]),(R[43],R[43].actions[2]),
    (R[43],R[43].actions[3]),(R[43],R[43].actions[4]),(R[43],R[43].actions[5])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have field := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  all_goals first
    | exact ⟨σ,i,fired,time,(tagParts (s := "SUPI") (t := "SUPI") field).2⟩
    | exact False.elim ((by decide : "K_gNB".toUTF8 ≠ "SUPI".toUTF8) (tagParts (s := "K_gNB") (t := "SUPI") field).1)
    | exact False.elim ((by decide : "K_SEAF".toUTF8 ≠ "SUPI".toUTF8) (tagParts (s := "K_SEAF") (t := "SUPI") field).1)
    | exact False.elim ((by decide : "K_AMF".toUTF8 ≠ "SUPI".toUTF8) (tagParts (s := "K_AMF") (t := "SUPI") field).1)
    | exact False.elim ((by decide : "K_gNB_star".toUTF8 ≠ "SUPI".toUTF8) (tagParts (s := "K_gNB_star") (t := "SUPI") field).1)

/-- A subscriber's permanent identity can become known only through its direct
disclosure or disclosure of a home-network key used for that subscriber's SUCI. -/
theorem secret_supi_proof : secret_supi := by
  classical
  intro tr adm θ ht s hs t claim
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨σ,i,finish,rfl,keyEq⟩ := subscriberEmitter valid (p := s) claim
  obtain ⟨j,ρ,issued,owner⟩ := Subscriber.userOrigin valid finish
  have same := owner.trans keyEq
  by_cases direct : Released ex (ρ supi)
  · obtain ⟨u,rev⟩ := direct
    have honest := (finish.firingAt valid).action R[43].actions[8] (List.getElem_mem ..)
    have tagEq : cls (tag "SUPI" (ρ supi)) = cls (tag "SUPI" s) := pairClassCong rfl same
    rw [owner,tagEq] at rev
    exact Or.inr (Or.inl ⟨σ supi,T.built_term (by intro h; contradiction) finish.sorted (.var supi) rfl,u,rev,honest⟩)
  by_cases home : HomeCompromise ex (cls (ρ supi))
  · apply Or.inr ∘ Or.inr
    change HomeCompromise ex (cls s)
    rwa [← same]
  apply Or.inl
  rintro ⟨u,known⟩
  let send := T.protocolAndDeductionRules[46]
  obtain ⟨ep,mem,δ,k,step,_,eq⟩ := Execution.fired_of_action valid known
  change ep ∈ [(send,send.actions[0])] at mem
  obtain rfl := List.mem_singleton.mp mem
  have input := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  apply privateInput valid issued direct home step send.premises[0] (List.getElem_mem ..) true
  change (⟨"K",true,[cls (deductionVarX.inst δ)]⟩ : GFact FV PV E) = _
  rw [show cls (deductionVarX.inst δ) = cls s from input,← same]

end «5G_n2_handover»
