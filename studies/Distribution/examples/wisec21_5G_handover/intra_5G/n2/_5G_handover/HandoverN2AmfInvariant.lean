import Distribution.examples.wisec21_5G_handover.intra_5G.n2._5G_handover.HandoverN2KeyClasses

namespace «5G_n2_handover».Amf
open Tamarin.Semantics GroundExecution Seaf Subscriber Exposure ConstructorOccurrence
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem countDifferent {ex} (e : Basis ex) (m : Mode) : cls count ≠ cls (m.right e) := by
  cases m
  · exact Ne.symm (freshNotLiteral e.made "SUPI" "MAX_NAS_COUNT")
  · exact distinctTags (by decide)
private theorem keyDifferent {ex} (e : Basis ex) (m : Mode) (a b : Seaf.M) :
    cls (kd a b) ≠ cls (m.right e) := by
  cases m
  · exact kdNotFresh e.made "SUPI" _ _
  · exact kdNotLiteral _ _ _
private theorem radioDifferent {ex} (e : Basis ex) (m : Mode) {i r σ} (step : Execution.Fired T ex i r σ)
    (a b : Seaf.M) (node : String) : ¬ (cls (kd a b) = cls (m.left e) ∧ cls (σ (var node)) = cls (m.right e)) := by
  rintro ⟨left,right⟩
  cases m
  · exact kdNotFresh e.made "K_SEAF" _ _ left
  · exact freshNotLiteral step _ _ right

private theorem radioClear {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Basis ex) (m : Mode)
    {i σ} (fire : Execution.Fired T ex i R[14] σ) : ((model patternK (guard m e)).eval (msg σ "K_gNB")).2 = clear := by
  apply Classical.byContradiction
  intro hit
  obtain ⟨ep,found,τ,j,_,step,eq⟩ := fire.origin valid R[14].premises[0] (List.getElem_mem ..)
  change ep ∈ sessionSources at found
  simp only [sessionSources,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have raw := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[2]?) eq)
  all_goals first
    | exact (by decide : "K_AMF".toUTF8 ≠ "K_gNB".toUTF8) (tagParts (s := "K_AMF") (t := "K_gNB") raw).1
    | skip
  all_goals
    have value := (tagParts (s := "K_gNB") (t := "K_gNB") raw).2.symm
    first
      | exact countDifferent e m (markedPairFields _ _ value hit).2
      | exact radioDifferent e m step _ _ "TRAN_ID" (markedPairFields _ _ value hit)

private abbrev hopSources := [(R[8],R[8].conclusions[3]),(R[17],R[17].conclusions[1]),
  (R[18],R[18].conclusions[1]),(R[18],R[18].conclusions[2]),(R[44],R[44].conclusions[3])]
private theorem hopClear {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Basis ex) (m : Mode)
    {i σ} (fire : Execution.Fired T ex i R[15] σ) : ((model patternK (guard m e)).eval (nh σ)).2 = clear := by
  apply Classical.byContradiction
  intro hit
  obtain ⟨ep,found,τ,j,_,step,eq⟩ := fire.origin valid R[15].premises[0] (List.getElem_mem ..)
  change ep ∈ hopSources at found
  simp only [hopSources,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl
  all_goals
    have raw := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[3]?) eq)
    have value := (tagParts (s := "NH") (t := "NH") raw).2.symm
    first
      | exact countDifferent e m (markedPairFields _ _ value hit).2
      | exact keyDifferent e m _ _ (markedPairFields _ _ value hit).2
      | skip
  obtain ⟨b,fields⟩ := coreStart valid .keep step
  exact keyDifferent e m _ _ (fields.hop.trans (markedPairFields _ _ value hit).2)

def network : Columns := [("In",[0]),("K",[0]),("Out",[0]),("Sec",[3]),("SndS",[3])]
abbrev sites := obligations patternK network rules
abbrev kdfRule := T.protocolAndDeductionRules[58]
abbrev Blocked {ex : Exe} (m : Mode) (e : Basis ex) := ∀ {i σ}, Execution.Fired T ex i kdfRule σ →
  cls (msg σ "x1") = cls (m.left e) → cls (msg σ "x2") = cls (m.right e) → False

/-- Audit all six places where a marked KDF output can enter a network field.
Only an AMF credential reveal or a public KDF application can match. -/
theorem protectAmf {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Basis ex) (m : Mode)
    (quiet : Quiet m e) (blocked : Blocked m e) : Protected ex patternK (guard m e) (modelLaws _) network := by
  apply protect valid
  intro ep member i σ made
  change ep ∈ [sites[0],sites[1],sites[2],sites[3],sites[4],sites[5]] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact revealClear valid e m quiet made
  · exact radioClear valid e m made
  · exact hopClear valid e m made
  all_goals
    apply Classical.byContradiction
    intro hit
    have args := arguments_of_hit (symbol := patternK) hit
    have one := Option.some.inj (congrArg (fun xs : List Seaf.Q => xs[0]?) args)
    have two := Option.some.inj (congrArg (fun xs : List Seaf.Q => xs[1]?) args)
  · obtain ⟨b,fields⟩ := coreStart valid .keep made
    exact keyDifferent e m _ _ (fields.hop.trans two)
  · exact countDifferent e m two
  · exact blocked made one two

abbrev Known (ex : Exe) (m : Seaf.Q) := ∃ t, ex.trace.actionOccursAt (row "K" [m]) t

theorem kdfInputExcluded {ex : Exe} {a b : Seaf.M}
    (invariant : Protected ex patternK (exactArgs [cls a,cls b]) (modelLaws _) network)
    {i r σ} (step : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (value : p.inst E σ = ⟨"K",true,[cls (kd a b)]⟩) : False := by
  classical
  have safe := invariant step p mem
  rw [value] at safe
  have image := safe _ (List.mem_singleton_self _)
  change ((model patternK (exactArgs [cls a,cls b])).eval (kd a b)).2 = clear at image
  have mark := congrFun image [false]
  rw [applicationMark patternK _ [a,b]] at mark
  simp [exactArgs,clear] at mark

theorem kdfUnknown {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {a b : Seaf.M}
    (invariant : Protected ex patternK (exactArgs [cls a,cls b]) (modelLaws _) network) : ¬ Known ex (cls (kd a b)) := by
  rintro ⟨t,known⟩
  let send := T.protocolAndDeductionRules[46]
  obtain ⟨ep,mem,σ,i,seen,_,eq⟩ := Execution.fired_of_action valid known
  change ep ∈ [(send,send.actions[0])] at mem
  obtain rfl := List.mem_singleton.mp mem
  have key := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  apply kdfInputExcluded invariant seen send.premises[0] (List.getElem_mem ..)
  change (⟨"K",true,[cls (deductionVarX.inst σ)]⟩ : GFact FV PV E) = _
  rw [show cls (deductionVarX.inst σ) = cls (kd a b) from key]

abbrev Shielded {ex : Exe} (e : Basis ex) (m : Mode) :=
  Protected ex patternK (guard m e) (modelLaws _) network

theorem blockSeed {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Basis ex)
    (quiet : ¬ Seaf.Rev ex (cls (e.subst cn)) (e.subst key)) : Blocked .keep e := by
  intro i σ step first _
  apply Seaf.privateInput valid e.epoch e.made quiet step kdfRule.premises[0] (List.getElem_mem ..)
  change (⟨"K",true,[cls (msg σ "x1")]⟩ : GFact FV PV E) = _
  rw [first]; rfl

theorem blockSubscriber {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Basis ex)
    (quiet : ¬ Released ex (e.subst supi)) (home : ¬ HomeCompromise ex (cls (e.subst supi))) : Blocked .keep e := by
  intro i σ step _ second
  obtain ⟨u,τ,created,same⟩ : ∃ u τ, Execution.Fired T ex u R[7] τ ∧ cls (τ supi) = cls (e.subst supi) := by
    rcases e with ⟨k,θ,j,start⟩
    cases k
    · obtain ⟨ep,mem,τ,u,_,made,eq⟩ := start.origin valid R[8].premises[0] (List.getElem_mem ..)
      change ep ∈ [(R[7],R[7].conclusions[0])] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨u,τ,made,Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)⟩
    · obtain ⟨ep,mem,τ,u,_,made,eq⟩ := start.origin valid R[44].premises[4] (List.getElem_mem ..)
      change ep ∈ [(R[7],R[7].conclusions[0])] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨u,τ,made,Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)⟩
  have clean : ¬ Released ex (τ supi) := by
    rintro ⟨t,rev⟩
    have eq : cls (tag "SUPI" (τ supi)) = cls (tag "SUPI" (e.subst supi)) := pairClassCong rfl same
    exact quiet ⟨t,by rwa [← same,← eq]⟩
  apply Subscriber.privateInput valid created clean (same.symm ▸ home) step kdfRule.premises[1] (List.getElem_mem ..) true
  change (⟨"K",true,[cls (msg σ "x2")]⟩ : GFact FV PV E) = _
  rw [second,Mode.right,← same]

theorem blockRekey {ex : Exe} (e : Basis ex) (parent : Shielded e .keep) : Blocked .change e := by
  intro i σ step first _
  apply kdfInputExcluded parent step kdfRule.premises[0] (List.getElem_mem ..)
  change (⟨"K",true,[cls (msg σ "x1")]⟩ : GFact FV PV E) = _
  rw [first]; rfl
end «5G_n2_handover».Amf
