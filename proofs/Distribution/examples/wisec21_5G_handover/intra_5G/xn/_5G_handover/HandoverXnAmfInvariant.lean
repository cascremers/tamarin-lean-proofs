import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnKeyOccurrences

namespace «5G_xn_handover».KeySecurity
open Tamarin.Semantics GroundExecution Exposure ConstructorOccurrence
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Only plaintext positions reachable through the model's projections matter
to the AMF-key observation. A KDF nested under a different KDF stays opaque. -/
def network : Columns :=
[("In",[0]),
  ("Intermediate_key",[3]),
  ("K",[0]),
  ("Out",[0]),
  ("Sec",[3]),
  ("SndS",[3]),
  ("St_2_SRAN",[5]),
  ("St_3_SRAN",[5])]
abbrev sites := obligations patternK network rules
abbrev kdfRule := T.protocolAndDeductionRules[45]
abbrev MissingInput {ex : Exe} (e : Epoch ex) :=
  ∀ {i σ}, Execution.Fired T ex i kdfRule σ →
    cls (msg σ "x1") = cls (e.subst seed) → cls (msg σ "x2") = cls (e.subst supi) → False

/-- A public derivation of the exact key requires both secret inputs. The
other eight syntactic sites are credential reveals or radio-key derivations. -/
private theorem protectAmf {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (e : Epoch ex) (quiet : ¬ Rev ex (cls (e.subst supi)) "K_AMF" e.kamf) (blocked : MissingInput e) :
    Protected ex patternK (guardFor e) (modelLaws _) network := by
  apply protect valid
  intro ep member i σ made
  change ep ∈ [sites[0],sites[1],sites[2],sites[3],sites[4],sites[5],sites[6],sites[7],sites[8]] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  obtain ⟨n,value⟩ := e.fired.sorted seed
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact revealAmfClear valid e quiet made
    | exact revealRadioClear valid e made
    | skip
  all_goals
    apply Classical.byContradiction
    intro hit
    have parts := arguments_of_hit (symbol := patternK) hit
    have firstArg := Option.some.inj (congrArg (fun xs : List Q => xs[0]?) parts)
    first
      | exact kdNotFresh _ _ n (firstArg.trans (congrArg cls value))
      | exact storedDerived valid made R[15].premises[0] (List.getElem_mem ..) (msg σ "K_gNB")
          (List.Mem.head _) n (firstArg.trans (congrArg cls value))
      | exact storedDerived valid made R[16].premises[0] (List.getElem_mem ..) (msg σ "NH")
          (List.Mem.tail _ (List.Mem.head _)) n (firstArg.trans (congrArg cls value))
      | exact storedDerived valid made R[27].premises[0] (List.getElem_mem ..) (msg σ "K_AMF")
          (List.mem_singleton_self _) n (firstArg.trans (congrArg cls value))
      | exact blocked made firstArg (Option.some.inj (congrArg (fun xs : List Q => xs[1]?) parts))

abbrev Known (ex : Exe) (m : Q) := ∃ t, ex.trace.actionOccursAt (row "K" [m]) t

theorem kdfInputExcluded {ex : Exe} {a b : M}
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

theorem kdfUnknown {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {a b : M}
    (invariant : Protected ex patternK (exactArgs [cls a,cls b]) (modelLaws _) network) : ¬ Known ex (cls (kd a b)) := by
  rintro ⟨t,known⟩
  let send := T.protocolAndDeductionRules[36]
  obtain ⟨ep,mem,σ,i,seen,_,eq⟩ := Execution.fired_of_action valid known
  change ep ∈ [(send,send.actions[0])] at mem
  obtain rfl := List.mem_singleton.mp mem
  have key := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  apply kdfInputExcluded invariant seen send.premises[0] (List.getElem_mem ..)
  change (⟨"K",true,[cls (deductionVarX.inst σ)]⟩ : GFact FV PV E) = _
  rw [show cls (deductionVarX.inst σ) = cls (kd a b) from key]

theorem amfUnknown {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Epoch ex)
    (quiet : ¬ Rev ex (cls (e.subst supi)) "K_AMF" e.kamf) (blocked : MissingInput e) : ¬ Known ex (cls e.kamf) :=
  kdfUnknown valid (protectAmf valid e quiet blocked)

theorem noPublicAmf {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Epoch ex)
    (quiet : ¬ Rev ex (cls (e.subst supi)) "K_AMF" e.kamf) (blocked : MissingInput e)
    {i r σ} (step : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (input : p.inst E σ = ⟨"K",true,[cls e.kamf]⟩) : False :=
  kdfInputExcluded (protectAmf valid e quiet blocked) step p mem input

theorem blockSeed {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Epoch ex)
    (quiet : ¬ Rev ex (cls (e.subst supi)) "K_SEAF" (e.subst seed)) : MissingInput e := by
  intro i σ step first other
  rcases e with ⟨kind,h,τ,j,issued⟩
  cases kind <;> first | contradiction | skip
  all_goals
    apply noPublicInput valid _ issued quiet step kdfRule.premises[0] (List.getElem_mem ..)
    change (⟨"K",true,[cls (msg σ "x1")]⟩ : GFact FV PV E) = _
    rw [first] <;> rfl

theorem blockSubscriber {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Epoch ex)
    {j τ} (creation : Execution.Fired T ex j R[6] τ) (same : cls (τ supi) = cls (e.subst supi))
    (quiet : ¬ Rev ex (cls (e.subst supi)) "SUPI" (e.subst supi)) : MissingInput e := by
  intro i σ step first second
  have noUser : ¬ Rev ex (cls (τ supi)) "SUPI" (τ supi) := by
    rintro ⟨u,rev⟩
    have eq : cls (tag "SUPI" (τ supi)) = cls (tag "SUPI" (e.subst supi)) := pairClassCong rfl same
    exact quiet ⟨u,by rwa [← same,← eq]⟩
  apply noPublicInput valid .user creation noUser step kdfRule.premises[1] (List.getElem_mem ..)
  change (⟨"K",true,[cls (msg σ "x2")]⟩ : GFact FV PV E) = _
  rw [second,← same] <;> rfl

end «5G_xn_handover».KeySecurity
