import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnAmfInvariant

namespace «5G_xn_handover».KeySecurity
open Tamarin.Semantics GroundExecution Exposure ConstructorOccurrence
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev countLimit : M := .pub "MAX_NAS_COUNT".toUTF8
abbrev Epoch.kgnb {ex : Exe} (e : Epoch ex) := kd e.kamf countLimit
inductive Handover where | horizontal | vertical
def Handover.rule : Handover → Rule | .horizontal => R[20] | .vertical => R[21]

/-- At the two UE handover rules the AMF key and the initial radio key still
come from the same initialization or reset. -/
theorem radioBasis {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (l : Handover)
    {i σ} (step : Execution.Fired T ex i l.rule σ) :
    ∃ e : Epoch ex, cls (e.subst supi) = cls (σ supi) ∧ cls e.kamf = cls (msg σ "K_AMF") ∧
      cls e.kgnb = cls (msg σ "K_gNB") := by
  obtain ⟨ep,mem,τ,j,_,made,eq⟩ := step.origin valid (l.rule.premises[0]'(by cases l <;> decide)) (List.getElem_mem (h := by cases l <;> decide))
  have sources : ep ∈ [(R[7],R[7].conclusions[6]),(R[34],R[34].conclusions[6])] := by cases l <;> exact mem
  clear mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at sources
  rcases sources with rfl | rfl
  · have col (n : Nat) := congrArg (fun f : GFact FV PV E => f.args[n]?) eq
    refine ⟨⟨.initial,by decide,τ,j,made⟩,?_⟩
    cases l <;> exact ⟨Option.some.inj (col 0),Option.some.inj (col 4),Option.some.inj (col 5)⟩
  · have col (n : Nat) := congrArg (fun f : GFact FV PV E => f.args[n]?) eq
    refine ⟨⟨.reset,by decide,τ,j,made⟩,?_⟩
    cases l <;> exact ⟨Option.some.inj (col 0),Option.some.inj (col 4),Option.some.inj (col 5)⟩

theorem handoverUser {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (l : Handover)
    {i σ} (step : Execution.Fired T ex i l.rule σ) :
    ∃ τ j, Execution.Fired T ex j R[6] τ ∧ cls (τ supi) = cls (σ supi) := by
  cases l <;>
    (first | obtain ⟨ep,mem,τ,j,_,created,eq⟩ := step.origin valid R[20].premises[1] (List.getElem_mem ..)
           | obtain ⟨ep,mem,τ,j,_,created,eq⟩ := step.origin valid R[21].premises[1] (List.getElem_mem ..))
  all_goals
    change ep ∈ [(R[6],R[6].conclusions[0])] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨τ,j,created,Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)⟩

theorem kdNotLimit (a b : M) : cls (kd a b) ≠ cls countLimit :=
  Ne.symm (TamarinDyLean.public_ne_free_app signatureOK (by decide) _ (f := "KDF") (by decide +kernel)
    [a,b] (by change T.sig.hasSym "KDF" 2 = true; decide +kernel))

theorem freshNotLimit {r σ ex i} (step : Execution.Fired T ex i r σ) (v : String) :
    cls (σ (var v)) ≠ cls countLimit := by
  obtain ⟨n,value⟩ := step.sorted (var v)
  rw [value]
  exact TamarinDyLean.fresh_ne_public signatureOK _ _

/-- The CN's next-hop key is derived in the initial setup or reset, and
carried unchanged into the path-switch procedure. -/
theorem nextHopNotLimit {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (step : Execution.Fired T ex i R[27] σ) : cls (msg σ "NH") ≠ cls countLimit := by
  obtain ⟨ep,mem,τ,j,_,previous,eq⟩ := step.origin valid R[27].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[25],R[25].conclusions[0])] at mem
  obtain rfl := List.mem_singleton.mp mem
  have carry : cls (msg τ "NH") = cls (msg σ "NH") := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq)
  obtain ⟨ep,mem,ρ,u,_,_,eq⟩ := previous.origin valid R[25].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[7],R[7].conclusions[7]),(R[34],R[34].conclusions[7])] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  all_goals
    intro same
    exact kdNotLimit _ _ ((Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[4]?) eq)).trans (carry.trans same))

noncomputable abbrev radioGuard {ex : Exe} (e : Epoch ex) := exactArgs [cls e.kamf,cls countLimit]

private abbrev sessionSources := [(R[7],R[7].conclusions[1]),(R[7],R[7].conclusions[2]),
  (R[20],R[20].conclusions[1]),(R[21],R[21].conclusions[1]),
  (R[34],R[34].conclusions[1]),(R[34],R[34].conclusions[2])]

theorem radioAtAmfReveal {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Epoch ex)
    {i σ} (step : Execution.Fired T ex i R[12] σ) : ((model patternK (radioGuard e)).eval (msg σ "K_AMF")).2 = clear := by
  classical
  apply Classical.byContradiction
  intro hit
  obtain ⟨ep,mem,τ,j,_,made,eq⟩ := step.origin valid R[12].premises[0] (List.getElem_mem ..)
  change ep ∈ sessionSources at mem
  simp only [sessionSources,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have field := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) eq)
  all_goals first
    | exact (by decide : "K_gNB".toUTF8 ≠ "K_AMF".toUTF8) (tagParts (s := "K_gNB") (t := "K_AMF") field).1
    | exact freshNotLimit made "SUPI" (markedPairFields e.kamf countLimit
        (tagParts (s := "K_AMF") (t := "K_AMF") field).2.symm hit).2

theorem radioAtRadioReveal {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Epoch ex)
    (quiet : ¬ Rev ex (cls (e.subst supi)) "K_gNB" e.kgnb) {i σ} (step : Execution.Fired T ex i R[13] σ) :
    ((model patternK (radioGuard e)).eval (msg σ "K_gNB")).2 = clear := by
  classical
  apply Classical.byContradiction
  intro hit
  obtain ⟨ep,mem,τ,j,_,made,eq⟩ := step.origin valid R[13].premises[0] (List.getElem_mem ..)
  change ep ∈ sessionSources at mem
  have direct (owner : cls (τ supi) = cls (σ supi)) (keyEq : cls (msg σ "K_gNB") = cls (kd (kd (τ seed) (τ supi)) countLimit)) : False := by
    have parts := markedPairFields e.kamf countLimit keyEq hit
    have subscriber := (fieldsK parts.1).2
    have keySame : cls (msg σ "K_gNB") = cls e.kgnb := keyEq.trans (kCong parts.1 rfl)
    have tagEq : cls (tag "K_gNB" (msg σ "K_gNB")) = cls (tag "K_gNB" e.kgnb) := pairClassCong rfl keySame
    have event := (step.firingAt valid).action R[13].actions[0] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "Rev" [cls (σ supi),cls (tag "K_gNB" (msg σ "K_gNB"))]) _ at event
    rw [← owner,subscriber,tagEq] at event
    exact quiet ⟨_,event⟩
  simp only [sessionSources,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have field := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[2]?) eq)
  all_goals first
    | exact (by decide : "K_AMF".toUTF8 ≠ "K_gNB".toUTF8) (tagParts (s := "K_AMF") (t := "K_gNB") field).1
    | exact direct (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq))
        (tagParts (s := "K_gNB") (t := "K_gNB") field).2.symm
    | exact freshNotLimit made "TRAN_ID" (markedPairFields e.kamf countLimit
        (tagParts (s := "K_gNB") (t := "K_gNB") field).2.symm hit).2

/-- Deriving the initial radio key requires the AMF key. Each other KDF
at a network output uses a fresh radio identifier or a next-hop key as its second input. -/
theorem protectRadio {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Epoch ex)
    (radioQuiet : ¬ Rev ex (cls (e.subst supi)) "K_gNB" e.kgnb)
    (amfQuiet : ¬ Rev ex (cls (e.subst supi)) "K_AMF" e.kamf) (blocked : MissingInput e) :
    Protected ex patternK (radioGuard e) (modelLaws _) network := by
  apply protect valid
  intro ep member i σ made
  change ep ∈ [sites[0],sites[1],sites[2],sites[3],sites[4],sites[5],sites[6],sites[7],sites[8]] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact radioAtAmfReveal valid e made
    | exact radioAtRadioReveal valid e radioQuiet made
    | skip
  all_goals
    apply Classical.byContradiction
    intro hit
    have parts := arguments_of_hit (symbol := patternK) hit
    have second := Option.some.inj (congrArg (fun xs : List Q => xs[1]?) parts)
    first
      | exact kdNotLimit _ _ second
      | exact freshNotLimit made "TRAN_ID" second
      | exact nextHopNotLimit valid made second
      | apply noPublicAmf valid e amfQuiet blocked made kdfRule.premises[0] (List.getElem_mem ..)
        change (⟨"K",true,[cls (msg σ "x1")]⟩ : GFact FV PV E) = _
        rw [show cls (msg σ "x1") = cls e.kamf from Option.some.inj (congrArg (fun xs : List Q => xs[0]?) parts)]

end «5G_xn_handover».KeySecurity
