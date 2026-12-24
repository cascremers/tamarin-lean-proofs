import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.TraceTheory
import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2Seaf
import TamarinDyLean.Replay.Semantics

#tamarin_dylean «5G_n2_handover».deep as «5G_n2_handover».SeafModel
namespace «5G_n2_handover».SeafModel
#tamarin_model_correspondence
end «5G_n2_handover».SeafModel

namespace «5G_n2_handover»
open Tamarin.Semantics Seaf
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem tagParts {s t : String} {x y : M} (h : cls (tag s x) = cls (tag t y)) :
    s.toUTF8 = t.toUTF8 ∧ cls x = cls y := by
  have p := pairClassParts (by decide +kernel) (by decide +kernel) h
  have sigOK : TamarinDyLean.SigOK T.sig := TamarinDyLean.SigOK.of_fragment
    SeafModel.bytes_disjoint SeafModel.confluent (TamarinDyLean.parts_of_report SeafModel.fragment).1
  exact ⟨Term.pub.inj (TamarinDyLean.freeMessage_injective sigOK (by decide) rfl rfl p.1),p.2⟩

/-- Only the core network completing context release emits this secrecy claim. -/
private theorem seafEmitter {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    {p : M} {t : Rat} (seen : ex.trace.actionOccursAt (row "Secret" [cls (tag "K_SEAF" p)]) t) :
    ∃ σ i, Execution.Fired T ex i R[43] σ ∧ t = ((i+1 : Nat) : Rat) ∧ cls (σ key) = cls p := by
  obtain ⟨ep,mem,σ,i,fired,time,eq⟩ := Execution.fired_of_action valid seen
  change ep ∈ [(R[23],R[23].actions[11]),(R[24],R[24].actions[12]),(R[43],R[43].actions[2]),
    (R[43],R[43].actions[3]),(R[43],R[43].actions[4]),(R[43],R[43].actions[5])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have field := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  · exact False.elim ((by decide : "K_gNB".toUTF8 ≠ "K_SEAF".toUTF8) (tagParts (s := "K_gNB") (t := "K_SEAF") field).1)
  · exact False.elim ((by decide : "K_gNB".toUTF8 ≠ "K_SEAF".toUTF8) (tagParts (s := "K_gNB") (t := "K_SEAF") field).1)
  · exact ⟨σ,i,fired,time,(tagParts (s := "K_SEAF") (t := "K_SEAF") field).2⟩
  · exact False.elim ((by decide : "K_AMF".toUTF8 ≠ "K_SEAF".toUTF8) (tagParts (s := "K_AMF") (t := "K_SEAF") field).1)
  · exact False.elim ((by decide : "K_gNB_star".toUTF8 ≠ "K_SEAF".toUTF8) (tagParts (s := "K_gNB_star") (t := "K_SEAF") field).1)
  · exact False.elim ((by decide : "SUPI".toUTF8 ≠ "K_SEAF".toUTF8) (tagParts (s := "SUPI") (t := "K_SEAF") field).1)

/-- A known K_SEAF was explicitly revealed for an actor recorded as honest
when the core network completed the handover. This covers initial and reset keys. -/
theorem secret_k_seaf_proof : secret_k_seaf := by
  classical
  intro tr adm θ ht p hp t claim
  obtain ⟨ex,valid,rfl⟩ := adm.1
  obtain ⟨σ,i,finish,rfl,keyEq⟩ := seafEmitter valid (p := p) claim
  obtain ⟨k,j,τ,issue,owner,raw⟩ := issuingEpoch valid finish
  have same := raw.trans keyEq
  by_cases leak : Rev ex (cls (τ cn)) (τ key)
  · obtain ⟨u,rev⟩ := leak
    have honest := (finish.firingAt valid).action R[43].actions[9] (List.getElem_mem ..)
    have tagEq : cls (tag "K_SEAF" (τ key)) = cls (tag "K_SEAF" p) := pairClassCong rfl same
    rw [owner,tagEq] at rev
    exact Or.inr ⟨σ cn,T.built_term (by intro h; contradiction) finish.sorted (.var cn) rfl,u,rev,honest⟩
  · apply Or.inl
    rintro ⟨u,known⟩
    exact unlearned valid k issue leak ⟨u,same.symm ▸ known⟩

end «5G_n2_handover»
