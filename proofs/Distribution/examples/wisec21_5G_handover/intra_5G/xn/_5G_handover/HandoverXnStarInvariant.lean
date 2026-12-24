import Distribution.examples.wisec21_5G_handover.intra_5G.xn._5G_handover.HandoverXnNextHop
import TamarinDyLean.ProtocolProofs.PremiseBefore

namespace «5G_xn_handover».KeySecurity
open Tamarin.Semantics GroundExecution Exposure ConstructorOccurrence
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

noncomputable abbrev starGuard {ex} (e : Epoch ex) (m : Handover) (node : M) := exactArgs [cls (m.parent e),cls node]

section
variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (e : Epoch ex) (m : Handover)
variable {i σ} (finish : Execution.Fired T ex i R[33] σ)
include valid finish

private theorem starAtAmf {j τ} (step : Execution.Fired T ex j R[12] τ) :
    ((model patternK (starGuard e m (σ target))).eval (msg τ "K_AMF")).2 = clear := by
  apply Classical.byContradiction
  intro hit
  obtain ⟨ep,found,δ,_,_,made,eq⟩ := step.origin valid R[12].premises[0] (List.getElem_mem ..)
  change ep ∈ sessionSources at found
  simp only [sessionSources,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have raw := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[2]?) eq)
  all_goals first
    | exact (by decide : "K_gNB".toUTF8 ≠ "K_AMF".toUTF8) (tagParts (s := "K_gNB") (t := "K_AMF") raw).1
    | exact derivedNotFresh made "K_SEAF" _ _ (markedPairFields _ _ (tagParts (s := "K_AMF") (t := "K_AMF") raw).2.symm hit).1.symm

private theorem starAtRadio (quiet : ¬ Rev ex (cls (σ target)) "K_gNB" (m.child e (σ target))) {j τ}
    (step : Execution.Fired T ex j R[13] τ) : ((model patternK (starGuard e m (σ target))).eval (msg τ "K_gNB")).2 = clear := by
  apply Classical.byContradiction
  intro hit
  obtain ⟨ep,found,δ,u,_,_,eq⟩ := step.origin valid R[13].premises[0] (List.getElem_mem ..)
  change ep ∈ sessionSources at found
  have release {a : M} (node : cls (δ target) = cls (τ (var "RAN_ID")))
      (value : cls (msg τ "K_gNB") = cls (kd a (δ target))) : False := by
    have parts := markedPairFields _ _ value hit
    have tagEq : cls (tag "K_gNB" (msg τ "K_gNB")) = cls (tag "K_gNB" (m.child e (σ target))) :=
      pairClassCong rfl (value.trans (kCong parts.1 parts.2))
    have event := (step.firingAt valid).action R[13].actions[1] (List.getElem_mem ..)
    change ex.trace.actionOccursAt (row "Rev" [cls (τ (var "RAN_ID")),cls (tag "K_gNB" (msg τ "K_gNB"))]) _ at event
    rw [← node,parts.2,tagEq] at event
    exact quiet ⟨_,event⟩
  simp only [sessionSources,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have raw := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[2]?) eq)
  all_goals first
    | exact (by decide : "K_AMF".toUTF8 ≠ "K_gNB".toUTF8) (tagParts (s := "K_AMF") (t := "K_gNB") raw).1
    | exact freshNotLimit finish "TRAN_ID"
        (markedPairFields _ _ (tagParts (s := "K_gNB") (t := "K_gNB") raw).2.symm hit).2.symm
    | exact release (Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[1]?) eq)) (tagParts (s := "K_gNB") (t := "K_gNB") raw).2.symm

private theorem starAtHop {j τ} (step : Execution.Fired T ex j R[14] τ) :
    ((model patternK (starGuard e m (σ target))).eval (msg τ "NH")).2 = clear := by
  apply Classical.byContradiction
  intro hit
  obtain ⟨ep,found,δ,u,_,made,eq⟩ := step.origin valid R[14].premises[0] (List.getElem_mem ..)
  change ep ∈ hopSources at found
  simp only [hopSources,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl
  all_goals
    have raw := Option.some.inj (congrArg (fun p : GFact FV PV E => p.args[3]?) eq)
    have parts := markedPairFields _ _ (tagParts (s := "NH") (t := "NH") raw).2.symm hit
    first | exact derivedNotFresh finish "TRAN_ID" _ _ parts.2 | skip
  obtain ⟨a,b,c,carry⟩ := coreHopShape valid made
  exact derivedNotFresh finish "TRAN_ID" _ _ (carry.symm.trans parts.2)

abbrev ChannelRelease (ex : Exe) (owner : Q) := ∃ k,
  ex.trace.actionOccursAt (row "Rev" [owner,cls (.pub "secureChannel".toUTF8)]) k
private def Routed (owner : Q) (p : GFact FV PV E) :=
  (p.name = "Sec" ∨ p.name = "SndS") ∧ p.args[2]? = some owner
def Handover.label : Handover → String | .horizontal => "K_gNB" | .vertical => "NH"

/-- Xn handover requests transport the target key on a channel addressed to
that target. Disclosing such a request records compromise of its receiver. -/
theorem starUnknown (quiet : ¬ Rev ex (cls (σ target)) "K_gNB" (m.child e (σ target)))
    (parent : ¬ Rev ex (cls (e.subst supi)) m.label (m.parent e)) (secure : ¬ ChannelRelease ex (cls (σ target)))
    (amf : ¬ Rev ex (cls (e.subst supi)) "K_AMF" e.kamf) (blocked : MissingInput e) :
    ¬ Known ex (cls (m.child e (σ target))) := by
  classical
  rintro ⟨t,known⟩
  let send := T.protocolAndDeductionRules[36]
  obtain ⟨ep,found,ρ,k,seen,_,eq⟩ := Execution.fired_of_action valid known
  change ep ∈ [(send,send.actions[0])] at found
  obtain rfl := List.mem_singleton.mp found
  have key := Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) eq)
  let C := Clear (starGuard e m (σ target)) (modelLaws _) starNetwork
  let route := Routed (cls (σ target))
  have inv := seen.premiseBefore valid (cutoff := k) (fun f => C f ∨ route f) (by
    intro j s τ _ fire member pre q hq
    by_cases clear : C (q.inst E τ)
    · exact .inl clear
    by_cases good : ∀ a ∈ s.premises, C (a.inst E τ)
    · obtain ⟨v,site,hit⟩ := site_or_input (T := T) patternK (starGuard e m (σ target)) (modelLaws _) starNetwork member fire.sorted hq clear good
      change (s,v) ∈ [starSites[0],starSites[1],starSites[2],starSites[3],starSites[4],starSites[5],starSites[6]] at site
      simp only [List.mem_cons,List.not_mem_nil,or_false] at site
      rcases site with eq|eq|eq|eq|eq|eq|eq <;> cases eq
      · exact (hit (starAtAmf valid e m finish fire)).elim
      · exact (hit (starAtRadio valid e m finish quiet fire)).elim
      · exact (hit (starAtHop valid e m finish fire)).elim
      all_goals
        have args := arguments_of_hit (symbol := patternK) hit
        have right := Option.some.inj (congrArg (fun xs : List Q => xs[1]?) args)
      · change q ∈ [R[15].conclusions[0],R[15].conclusions[1]] at hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl
        · apply False.elim ∘ clear
          exact good R[15].premises[3] (List.getElem_mem ..)
        · exact .inr ⟨Or.inr rfl,congrArg some right⟩
      · change q ∈ [R[16].conclusions[0],R[16].conclusions[1]] at hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl
        · apply False.elim ∘ clear
          intro x hx
          obtain rfl := List.mem_singleton.mp hx
          have ncc := good R[16].premises[3] (List.getElem_mem ..) _ (List.mem_singleton_self _)
          change ((model patternK (starGuard e m (σ target))).eval (msg τ "NCC")).2 = Exposure.clear at ncc
          funext path
          change (((model patternK (starGuard e m (σ target))).eval (msg τ "NCC")).2 path || false) = false
          rw [ncc]
          rfl
        · exact .inr ⟨Or.inr rfl,congrArg some right⟩
      · obtain ⟨a,b,c,carry⟩ := coreHopShape valid fire
        exact (derivedNotFresh finish "TRAN_ID" _ _ (carry.symm.trans right)).elim
      · apply False.elim
        have first : cls (msg τ "x1") = cls (m.parent e) := Option.some.inj (congrArg (fun xs : List Q => xs[0]?) args)
        have input : kdfRule.premises[0].inst E τ = ⟨"K",true,[cls (m.parent e)]⟩ := by
          change (⟨"K",true,[cls (msg τ "x1")]⟩ : GFact FV PV E) = _
          rw [first]
        cases m
        · exact kdfInputExcluded (protectRadio valid e parent amf blocked) fire _ (List.getElem_mem ..) input
        · exact nextInput valid e parent amf blocked fire _ (List.getElem_mem ..) input
    · have failed : ∃ a ∈ s.premises, ¬ C (a.inst E τ) := by simpa using good
      obtain ⟨a,ha,fail⟩ := failed
      obtain ⟨kind,receiver⟩ := (pre a ha).resolve_left fail
      change a.name = "Sec" ∨ a.name = "SndS" at kind
      have channel : s ∈ rules.filter (fun r => r.premises.any fun f => f.name == "Sec" || f.name == "SndS") := by
        apply List.mem_filter.mpr
        exact ⟨member,List.any_eq_true.mpr ⟨a,ha,by simpa only [Bool.or_eq_true,beq_iff_eq] using kind⟩⟩
      change s ∈ [R[0],R[1],R[3]] at channel
      simp only [List.mem_cons,List.not_mem_nil,or_false] at channel
      rcases channel with rfl|rfl|rfl
      all_goals
        obtain rfl := List.mem_singleton.mp ha
        obtain rfl := List.mem_singleton.mp hq
      · exact .inr ⟨Or.inl rfl,receiver⟩
      · exact (clear (by intro x hx; contradiction)).elim
      · have rev := (fire.firingAt valid).action R[3].actions[0] (List.getElem_mem ..)
        change ex.trace.actionOccursAt (row "Rev" [cls (msg τ "B"),cls (.pub "secureChannel".toUTF8)]) _ at rev
        have same : cls (msg τ "B") = cls (σ target) := Option.some.inj receiver
        exact (secure ⟨_,same ▸ rev⟩).elim) (Nat.le_refl k) send.premises[0] (List.getElem_mem ..)
  have input : send.premises[0].inst E ρ = ⟨"K",true,[cls (m.child e (σ target))]⟩ := by
    change (⟨"K",true,[cls (deductionVarX.inst ρ)]⟩ : GFact FV PV E) = _
    rw [show cls (deductionVarX.inst ρ) = cls (m.child e (σ target)) from key]
  rw [input] at inv
  rcases inv with safe|⟨bad,_⟩
  · exact clearKeyFalse safe
  · exact (by decide : ¬ ("K" = "Sec" ∨ "K" = "SndS")) bad

end
end «5G_xn_handover».KeySecurity
