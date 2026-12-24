import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2NextHop

namespace «5G_n2_handover».Amf
open Tamarin.Semantics GroundExecution Seaf Subscriber Exposure ConstructorOccurrence
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

noncomputable abbrev starGuard {ex} (e : Basis ex) (m : Mode) (node : Seaf.M) := exactArgs [cls (m.parent e),cls node]

section
variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Basis ex) (m : Mode)
variable {r i σ} (finish : Execution.Fired T ex i r σ)
include valid finish

private theorem starAtAmf {j τ} (step : Execution.Fired T ex j R[13] τ) :
    ((model patternK (starGuard e m (σ tran))).eval (amf τ)).2 = clear := by
  apply Classical.byContradiction
  intro hit
  obtain ⟨b,n,_,raw⟩ := revealSource valid step
  rw [n.shape b] at raw
  have parts := markedPairFields _ _ raw.symm hit
  cases n
  · exact kdNotFresh b.made "K_SEAF" _ _ parts.1.symm
  · exact freshNotLiteral finish "TRAN_ID" "0x01" parts.2.symm

private theorem starAtRadio (quiet : ¬ Disclosure ex (cls (σ tran)) "K_gNB" (m.starKey e (σ tran))) {j τ}
    (step : Execution.Fired T ex j R[14] τ) : ((model patternK (starGuard e m (σ tran))).eval (msg τ "K_gNB")).2 = clear := by
  apply Classical.byContradiction
  intro hit
  obtain ⟨ep,found,δ,u,_,_,eq⟩ := step.origin valid R[14].premises[0] (List.getElem_mem ..)
  change ep ∈ sessionSources at found
  have release {a : Seaf.M} (node : cls (δ tran) = cls (τ (var "RAN_ID")))
      (value : cls (msg τ "K_gNB") = cls (kd a (δ tran))) : False := by
    have parts := markedPairFields _ _ value hit
    have tagEq : cls (tag "K_gNB" (msg τ "K_gNB")) = cls (tag "K_gNB" (m.starKey e (σ tran))) :=
      pairClassCong rfl (value.trans (kCong parts.1 parts.2))
    have event := (step.firingAt valid).action R[14].actions[1] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "Rev" [cls (τ (var "RAN_ID")),cls (tag "K_gNB" (msg τ "K_gNB"))]) _ at event
    rw [← node,parts.2,tagEq] at event
    exact quiet ⟨_,event⟩
  simp only [sessionSources,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have raw := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[2]?) eq)
  all_goals first
    | exact (by decide : "K_AMF".toUTF8 ≠ "K_gNB".toUTF8) (Amf.tagParts (s := "K_AMF") (t := "K_gNB") raw).1
    | exact freshNotLiteral finish "TRAN_ID" "MAX_NAS_COUNT"
        (markedPairFields _ _ (Amf.tagParts (s := "K_gNB") (t := "K_gNB") raw).2.symm hit).2.symm
    | exact release (Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[1]?) eq)) (Amf.tagParts (s := "K_gNB") (t := "K_gNB") raw).2.symm

private theorem starAtHop {j τ} (step : Execution.Fired T ex j R[15] τ) :
    ((model patternK (starGuard e m (σ tran))).eval (nh τ)).2 = clear := by
  apply Classical.byContradiction
  intro hit
  obtain ⟨ep,found,δ,u,_,made,eq⟩ := step.origin valid R[15].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[3]),(R[17],R[17].conclusions[1]),(R[18],R[18].conclusions[1]),
    (R[18],R[18].conclusions[2]),(R[44],R[44].conclusions[3])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl
  all_goals
    have raw := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[3]?) eq)
    have parts := markedPairFields _ _ (Amf.tagParts (s := "NH") (t := "NH") raw).2.symm hit
    first | exact kdNotFresh finish "TRAN_ID" _ _ parts.2
          | exact freshNotLiteral finish "TRAN_ID" "MAX_NAS_COUNT" parts.2.symm
          | skip
  obtain ⟨b,fields⟩ := coreStart valid .keep made
  exact kdNotFresh finish "TRAN_ID" _ _ (fields.hop.trans parts.2)

theorem starProtected (quiet : ¬ Disclosure ex (cls (σ tran)) "K_gNB" (m.starKey e (σ tran)))
    (hop : NextQuiet e m) (secure : ¬ ChannelRelease ex (cls (e.subst cn))) (parent : Shielded e m) :
    Protected ex patternK (starGuard e m (σ tran)) (modelLaws _) network := by
  apply protect valid
  intro ep member j τ made
  change ep ∈ [sites[0],sites[1],sites[2],sites[3],sites[4],sites[5]] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact starAtAmf valid e m finish made
  · exact starAtRadio valid e m finish quiet made
  · exact starAtHop valid e m finish made
  all_goals
    apply Classical.byContradiction
    intro hit
    have args := arguments_of_hit (symbol := patternK) hit
    have two := Option.some.inj (congrArg (fun xs : List Seaf.Q => xs[1]?) args)
  · obtain ⟨b,fields⟩ := coreStart valid .keep made
    exact kdNotFresh finish "TRAN_ID" _ _ (fields.hop.trans two)
  · exact freshNotLiteral finish "TRAN_ID" "MAX_NAS_COUNT" two.symm
  · apply nextInput valid e m hop secure parent made kdfRule.premises[0] (List.getElem_mem ..)
    change (⟨"K",true,[cls (msg τ "x1")]⟩ : GFact FV PV E) = _
    rw [show cls (msg τ "x1") = cls (m.parent e) from Option.some.inj (congrArg (fun xs : List Seaf.Q => xs[0]?) args)]

theorem starUnknown (quiet : ¬ Disclosure ex (cls (σ tran)) "K_gNB" (m.starKey e (σ tran)))
    (hop : NextQuiet e m) (secure : ¬ ChannelRelease ex (cls (e.subst cn))) (parent : Shielded e m) :
    ¬ Known ex (cls (m.starKey e (σ tran))) :=
  kdfUnknown valid (starProtected valid e m finish quiet hop secure parent)

end
end «5G_n2_handover».Amf
