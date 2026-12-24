import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2AmfInvariant

namespace «5G_n2_handover».Amf
open Tamarin.Semantics GroundExecution Seaf Subscriber Exposure ConstructorOccurrence
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

noncomputable abbrev radioGuard {ex : Exe} (e : Basis ex) := exactArgs [cls e.base,cls count]

private theorem radioAtAmfReveal {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Basis ex)
    {i σ} (step : Execution.Fired T ex i R[13] σ) : ((model patternK (radioGuard e)).eval (amf σ)).2 = clear := by
  apply Classical.byContradiction
  intro hit
  obtain ⟨b,n,_,raw⟩ := revealSource valid step
  rw [n.shape b] at raw
  have right := (markedPairFields e.base count raw.symm hit).2
  cases n
  · exact freshNotLiteral b.made "SUPI" "MAX_NAS_COUNT" right
  · exact distinctTags (by decide : "0x01".toUTF8 ≠ "MAX_NAS_COUNT".toUTF8) right

theorem radioAtRadioReveal {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Basis ex)
    (quiet : ¬ Disclosure ex (cls (e.subst supi)) "K_gNB" e.radio) {i σ} (step : Execution.Fired T ex i R[14] σ) :
    ((model patternK (radioGuard e)).eval (msg σ "K_gNB")).2 = clear := by
  classical
  apply Classical.byContradiction
  intro hit
  obtain ⟨ep,mem,τ,j,_,made,eq⟩ := step.origin valid R[14].premises[0] (List.getElem_mem ..)
  change ep ∈ sessionSources at mem
  have direct (owner : cls (τ supi) = cls (σ supi)) (keyEq : cls (msg σ "K_gNB") = cls (kd (kd (τ key) (τ supi)) count)) : False := by
    have parts := markedPairFields e.base count keyEq hit
    have subscriber := (fieldsK parts.1).2
    have keySame : cls (msg σ "K_gNB") = cls e.radio := keyEq.trans (kCong parts.1 rfl)
    have tagEq : cls (tag "K_gNB" (msg σ "K_gNB")) = cls (tag "K_gNB" e.radio) := pairClassCong rfl keySame
    have event := (step.firingAt valid).action R[14].actions[0] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "Rev" [cls (σ supi),cls (tag "K_gNB" (msg σ "K_gNB"))]) _ at event
    rw [← owner,subscriber,tagEq] at event
    exact quiet ⟨_,event⟩
  simp only [sessionSources,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have field := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) eq)
  all_goals first
    | exact (by decide : "K_AMF".toUTF8 ≠ "K_gNB".toUTF8) (Amf.tagParts (s := "K_AMF") (t := "K_gNB") field).1
    | exact direct (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq))
        (Amf.tagParts (s := "K_gNB") (t := "K_gNB") field).2.symm
    | exact freshNotLiteral made "TRAN_ID" "MAX_NAS_COUNT" (markedPairFields e.base count
        (Amf.tagParts (s := "K_gNB") (t := "K_gNB") field).2.symm hit).2

private theorem updatedDifferent {ex} (e : Basis ex) (a : Seaf.M) : cls (kd a rekey) ≠ cls e.base :=
  fun eq => freshNotLiteral e.made "SUPI" "0x01" (fieldsK eq).2.symm

private theorem radioAtHopReveal {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Basis ex)
    {i σ} (fire : Execution.Fired T ex i R[15] σ) : ((model patternK (radioGuard e)).eval (nh σ)).2 = clear := by
  apply Classical.byContradiction
  intro hit
  obtain ⟨ep,found,τ,j,_,step,eq⟩ := fire.origin valid R[15].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[8],R[8].conclusions[3]),(R[17],R[17].conclusions[1]),
    (R[18],R[18].conclusions[1]),(R[18],R[18].conclusions[2]),(R[44],R[44].conclusions[3])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl
  all_goals
    have raw := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[3]?) eq)
    have value := (Amf.tagParts (s := "NH") (t := "NH") raw).2.symm
    first
      | exact kdNotLiteral _ _ "MAX_NAS_COUNT" (markedPairFields _ _ value hit).2
      | exact updatedDifferent e _ (markedPairFields _ _ value hit).1
      | skip
  obtain ⟨b,fields⟩ := coreStart valid .keep step
  exact kdNotLiteral _ _ "MAX_NAS_COUNT" (fields.hop.trans (markedPairFields _ _ value hit).2)

/-- The KDF used for the initial radio key differs from the KDF transmitted
after AMF rekeying. Public derivation requires the protected base AMF key. -/
theorem protectRadio {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Basis ex)
    (quiet : ¬ Disclosure ex (cls (e.subst supi)) "K_gNB" e.radio) (parent : Shielded e .keep) :
    Protected ex patternK (radioGuard e) (modelLaws _) network := by
  apply protect valid
  intro ep member i σ made
  change ep ∈ [sites[0],sites[1],sites[2],sites[3],sites[4],sites[5]] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact radioAtAmfReveal valid e made
  · exact radioAtRadioReveal valid e quiet made
  · exact radioAtHopReveal valid e made
  all_goals
    apply Classical.byContradiction
    intro hit
    have args := arguments_of_hit (symbol := patternK) hit
    have one := Option.some.inj (congrArg (fun xs : List Seaf.Q => xs[0]?) args)
    have two := Option.some.inj (congrArg (fun xs : List Seaf.Q => xs[1]?) args)
  · obtain ⟨b,fields⟩ := coreStart valid .keep made
    exact kdNotLiteral _ _ "MAX_NAS_COUNT" (fields.hop.trans two)
  · exact updatedDifferent e _ one
  · apply kdfInputExcluded parent made kdfRule.premises[0] (List.getElem_mem ..)
    change (⟨"K",true,[cls (msg σ "x1")]⟩ : GFact FV PV E) = _
    rw [show cls (msg σ "x1") = cls e.base from one]
    rfl

end «5G_n2_handover».Amf
