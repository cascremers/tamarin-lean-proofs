import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnRadioKeys

namespace «5G_xn_handover».KeySecurity
open Tamarin.Semantics GroundExecution CausalPredecessor
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev target := var "TRAN_ID"
abbrev star (σ : GSubst FV PV) := msg σ "K_gNB_star"
def Handover.salt {ex} (l : Handover) (e : Epoch ex) := match l with
  | .horizontal => countLimit | .vertical => e.kgnb
abbrev Handover.parent {ex} (l : Handover) (e : Epoch ex) := kd e.kamf (l.salt e)
abbrev Handover.child {ex} (l : Handover) (e : Epoch ex) (ran : M) := kd (l.parent e) ran
def Handover.old (l : Handover) (σ : GSubst FV PV) := match l with
  | .horizontal => msg σ "K_gNB" | .vertical => kd (msg σ "K_AMF") (msg σ "NH")

/-- The initial UE state fixes the seed, subscriber, AMF and the parent of the
target key. Both setup and reset place the initial radio key in the NH slot. -/
theorem starStart {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (l : Handover)
    {i σ} (step : Execution.Fired T ex i l.rule σ) : ∃ e : Epoch ex,
    cls (e.subst supi) = cls (σ supi) ∧ cls (e.subst seed) = cls (σ seed) ∧
    cls e.kamf = cls (msg σ "K_AMF") ∧ cls (l.parent e) = cls (l.old σ) := by
  obtain ⟨ep,mem,τ,j,_,made,eq⟩ := step.origin valid (l.rule.premises[0]'(by cases l <;> decide)) (List.getElem_mem (h := by cases l <;> decide))
  have sources : ep ∈ ueStarts := by cases l <;> exact mem
  simp only [ueStarts,List.mem_cons,List.not_mem_nil,or_false] at sources
  rcases sources with rfl | rfl
  all_goals have col (n : Nat) := congrArg (fun f : GFact FV PV E => f.args[n]?) eq
  · refine ⟨⟨.initial,by decide,τ,j,made⟩,?_⟩
    cases l <;> refine ⟨Option.some.inj (col 0),Option.some.inj (col 3),Option.some.inj (col 4),?_⟩
    · exact Option.some.inj (col 5)
    · exact kCong (Option.some.inj (col 4)) (Option.some.inj (col 6))
  · refine ⟨⟨.reset,by decide,τ,j,made⟩,?_⟩
    cases l <;> refine ⟨Option.some.inj (col 0),Option.some.inj (col 3),Option.some.inj (col 4),?_⟩
    · exact Option.some.inj (col 5)
    · exact kCong (Option.some.inj (col 4)) (Option.some.inj (col 6))

private def views : List TermProjection :=
  ["St_2_UE","St_3_UE","St_4_UE"].map fun n => ⟨n,false,[.arg 0,.arg 5,.arg 9]⟩
private abbrev starts := [(R[20],R[20].conclusions[0]),(R[21],R[21].conclusions[0])]

theorem starFinish {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (finish : Execution.Fired T ex i R[33] σ) : ∃ (e : Epoch ex) (l : Handover),
    cls (e.subst supi) = cls (σ supi) ∧ cls (l.child e (σ target)) = cls (star σ) := by
  obtain ⟨ep,mem,τ,j,_,made,eq⟩ := StateProvenance.originIn views starts (by decide +kernel) valid finish
    R[33].premises[0] (List.getElem_mem ..) (k := [cls (σ supi),cls (star σ),cls (σ target)]) rfl
  have shape (l : Handover) (step : Execution.Fired T ex j l.rule τ)
      (values : [cls (τ supi),cls (kd (l.old τ) (τ target)),cls (τ target)] =
        [cls (σ supi),cls (star σ),cls (σ target)]) : ∃ (e : Epoch ex) (l : Handover),
          cls (e.subst supi) = cls (σ supi) ∧ cls (l.child e (σ target)) = cls (star σ) := by
    obtain ⟨e,sub,_,_,parent⟩ := starStart valid l step
    obtain ⟨user,tail⟩ := List.cons.inj values
    obtain ⟨key,tail⟩ := List.cons.inj tail
    exact ⟨e,l,sub.trans user,(kCong parent (List.cons.inj tail).1.symm).trans key⟩
  simp only [starts,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact shape .horizontal made (Option.some.inj eq)
  · exact shape .vertical made (Option.some.inj eq)

/-- The CN always carries a next-hop KDF whose second input is itself a KDF. -/
theorem coreHopShape {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (step : Execution.Fired T ex i R[27] σ) : ∃ a b c : M, cls (msg σ "NH") = cls (kd a (kd b c)) := by
  obtain ⟨ep,mem,τ,_,_,prev,eq⟩ := step.origin valid R[27].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[25],R[25].conclusions[0])] at mem
  obtain rfl := List.mem_singleton.mp mem
  have carry : cls (msg τ "NH") = cls (msg σ "NH") := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq)
  obtain ⟨ep,mem,ρ,_,_,_,eq⟩ := prev.origin valid R[25].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[7],R[7].conclusions[7]),(R[34],R[34].conclusions[7])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  all_goals exact ⟨kd (ρ seed) (ρ supi),kd (ρ seed) (ρ supi),countLimit,
    carry.symm.trans (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq)).symm⟩

end «5G_xn_handover».KeySecurity
