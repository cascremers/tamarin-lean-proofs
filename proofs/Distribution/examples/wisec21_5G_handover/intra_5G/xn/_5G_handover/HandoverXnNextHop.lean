import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnStarOrigins

namespace «5G_xn_handover».KeySecurity
open Tamarin.Semantics GroundExecution Exposure ConstructorOccurrence
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

/-- Track public traffic and secure-channel payloads. The intermediate key
store is checked separately at the rule that explicitly releases its value. -/
def starNetwork : Columns := network.filter (fun c => c.1 != "Intermediate_key")
abbrev starSites := obligations patternK starNetwork rules
abbrev sessionSources := [(R[7],R[7].conclusions[1]),(R[7],R[7].conclusions[2]),
  (R[20],R[20].conclusions[1]),(R[21],R[21].conclusions[1]),
  (R[34],R[34].conclusions[1]),(R[34],R[34].conclusions[2])]
abbrev hopSources := [(R[7],R[7].conclusions[3]),(R[27],R[27].conclusions[1]),(R[34],R[34].conclusions[3])]

theorem derivedNotFresh {r σ ex i} (step : Execution.Fired T ex i r σ) (v : String) (a b : M) :
    cls (kd a b) ≠ cls (σ (var v)) := by
  obtain ⟨n,value⟩ := step.sorted (var v)
  rw [value]
  exact kdNotFresh a b n

noncomputable abbrev nextGuard {ex} (e : Epoch ex) := exactArgs [cls e.kamf,cls e.kgnb]

private theorem nextAtAmf {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Epoch ex)
    {i σ} (step : Execution.Fired T ex i R[12] σ) : ((model patternK (nextGuard e)).eval (msg σ "K_AMF")).2 = clear := by
  apply Classical.byContradiction
  intro hit
  obtain ⟨ep,found,τ,_,_,made,eq⟩ := step.origin valid R[12].premises[0] (List.getElem_mem ..)
  change ep ∈ sessionSources at found
  simp only [sessionSources,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have raw := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[2]?) eq)
  all_goals first
    | exact (by decide : "K_gNB".toUTF8 ≠ "K_AMF".toUTF8) (tagParts (s := "K_gNB") (t := "K_AMF") raw).1
    | exact derivedNotFresh made "SUPI" _ _ (markedPairFields _ _ (tagParts (s := "K_AMF") (t := "K_AMF") raw).2.symm hit).2.symm

private theorem nextAtRadio {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Epoch ex)
    {i σ} (step : Execution.Fired T ex i R[13] σ) : ((model patternK (nextGuard e)).eval (msg σ "K_gNB")).2 = clear := by
  apply Classical.byContradiction
  intro hit
  obtain ⟨ep,found,τ,_,_,made,eq⟩ := step.origin valid R[13].premises[0] (List.getElem_mem ..)
  change ep ∈ sessionSources at found
  simp only [sessionSources,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have raw := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[2]?) eq)
  all_goals first
    | exact (by decide : "K_AMF".toUTF8 ≠ "K_gNB".toUTF8) (tagParts (s := "K_AMF") (t := "K_gNB") raw).1
    | exact derivedNotFresh made "TRAN_ID" _ _ (markedPairFields _ _ (tagParts (s := "K_gNB") (t := "K_gNB") raw).2.symm hit).2.symm
    | exact kdNotLimit _ _ (markedPairFields _ _ (tagParts (s := "K_gNB") (t := "K_gNB") raw).2.symm hit).2.symm

private theorem nextAtReveal {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Epoch ex)
    (quiet : ¬ Rev ex (cls (e.subst supi)) "NH" (Handover.vertical.parent e))
    {i σ} (step : Execution.Fired T ex i R[14] σ) : ((model patternK (nextGuard e)).eval (msg σ "NH")).2 = clear := by
  apply Classical.byContradiction
  intro hit
  obtain ⟨ep,found,τ,j,_,made,eq⟩ := step.origin valid R[14].premises[0] (List.getElem_mem ..)
  change ep ∈ hopSources at found
  simp only [hopSources,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl
  all_goals
    have raw := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[3]?) eq)
    have shape := (tagParts (s := "NH") (t := "NH") raw).2.symm
    have parts := markedPairFields _ _ shape hit
  all_goals first
    | obtain ⟨a,b,c,carry⟩ := coreHopShape valid made
      exact kdNotLimit _ _ (fieldsK (carry.symm.trans parts.2)).2
    | skip
  all_goals
    have owner : cls (τ supi) = cls (σ supi) := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[0]?) eq)
    have tagEq : cls (tag "NH" (msg σ "NH")) = cls (tag "NH" (Handover.vertical.parent e)) := pairClassCong rfl (shape.trans (kCong parts.1 parts.2))
    have ev := (step.firingAt valid).action R[14].actions[0] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "Rev" [cls (σ supi),cls (tag "NH" (msg σ "NH"))]) _ at ev
    have user : cls (τ supi) = cls (e.subst supi) := (fieldsK parts.1).2
    rw [← owner,user,tagEq] at ev
    exact quiet ⟨_,ev⟩


theorem clearKeyFalse {a b : M} (h : Clear (exactArgs [cls a,cls b]) (modelLaws _) starNetwork
    ⟨"K",true,[cls (kd a b)]⟩) : False := by
  have image := h _ (List.mem_singleton_self _)
  change ((model patternK (exactArgs [cls a,cls b])).eval (kd a b)).2 = clear at image
  have mark := congrFun image [false]
  rw [applicationMark patternK _ [a,b]] at mark
  simp [exactArgs,clear] at mark

/-- The vertical parent can be made from its AMF key. Its only matching
stored reveal originates at the subscriber's setup or reset. -/
theorem nextInput {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Epoch ex)
    (quiet : ¬ Rev ex (cls (e.subst supi)) "NH" (Handover.vertical.parent e))
    (amf : ¬ Rev ex (cls (e.subst supi)) "K_AMF" e.kamf) (blocked : MissingInput e)
    {i r σ} (used : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (input : p.inst E σ = ⟨"K",true,[cls (Handover.vertical.parent e)]⟩) : False := by
  have invariant : Protected ex patternK (nextGuard e) (modelLaws _) starNetwork := by
    apply protect valid
    intro ep member j τ made
    change ep ∈ [starSites[0],starSites[1],starSites[2],starSites[3],starSites[4],starSites[5],starSites[6]] at member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact nextAtAmf valid e made
    · exact nextAtRadio valid e made
    · exact nextAtReveal valid e quiet made
    all_goals
      apply Classical.byContradiction
      intro hit
      have args := arguments_of_hit (symbol := patternK) hit
      have two := Option.some.inj (congrArg (fun xs : List Q => xs[1]?) args)
    · exact derivedNotFresh made "TRAN_ID" _ _ two.symm
    · exact derivedNotFresh made "TRAN_ID" _ _ two.symm
    · obtain ⟨a,b,c,carry⟩ := coreHopShape valid made
      exact kdNotLimit _ _ (fieldsK (carry.symm.trans two)).2
    · apply noPublicAmf valid e amf blocked made kdfRule.premises[0] (List.getElem_mem ..)
      change (⟨"K",true,[cls (msg τ "x1")]⟩ : GFact FV PV E) = _
      rw [show cls (msg τ "x1") = cls e.kamf from Option.some.inj (congrArg (fun xs : List Q => xs[0]?) args)]
  have safe := invariant used p mem
  rw [input] at safe
  exact clearKeyFalse safe

end «5G_xn_handover».KeySecurity
