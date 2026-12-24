import External._5g_prose_cp_aka_fix2._5G_ProSe_CP_AKA_fix2.SessionPaths
import External._5g_prose_up_aka_fix._5G_ProSe_UP_AKA_fix.SessionPaths
import TamarinDyLean.ProtocolProofs.ExposureBefore
import TamarinDyLean.ProtocolProofs.AllocationSlots
import TamarinDyLean.ProtocolProofs.AllocationSeparation

namespace CorpusLarge.Prose
open Tamarin.Semantics Exposure

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

inductive Variant | cp | up
  deriving DecidableEq

abbrev Variant.theory : Variant → Theory
  | .cp => CP_5G_Prose_authentication_protocol.deep
  | .up => UP_5G_Prose_authentication_protocol.deep
abbrev Variant.equations (m : Variant) := m.theory.sig.equations
abbrev Variant.Q (m : Variant) := MsgE FV PV m.equations
abbrev Variant.Exe (m : Variant) := Execution FV PV m.equations
abbrev M := Msg FV PV
abbrev Variant.cls (m : Variant) := Msg.cls (FreshValue := FV) (PublicConstant := PV) m.equations
abbrev fr (σ : GSubst FV PV) (x : String) := σ ⟨x,.fresh⟩
abbrev v (σ : GSubst FV PV) (x : String) := σ ⟨x,.msg⟩
abbrev pair (x y : M) : M := .app "pair" [x,y]
abbrev lit (x : String) : M := .pub x.toUTF8
abbrev row {E} (name : String) (args : List (MsgE FV PV E)) : GFact FV PV E := ⟨name,false,args⟩
abbrev col {E} {a b : List (MsgE FV PV E)} (h : a = b) (i : Nat) := congrArg (fun xs => xs[i]?) h
abbrev allRules (m : Variant) := m.theory.protocolAndDeductionRules ++ [freshRule]

/-- These two rules have identical deep syntax in the control-plane and
user-plane models. The source checks below include the persistent fact layout. -/
abbrev register := Variant.cp.theory.rules[7]
abbrev release := Variant.cp.theory.rules[9]
theorem registerAt (m : Variant) : m.theory.rules[7]'(by cases m <;> decide +kernel) = register := by cases m <;> rfl
theorem releaseAt (m : Variant) : m.theory.rules[9]'(by cases m <;> decide +kernel) = release := by cases m <;> rfl

private def publicColumns (m : Variant) : Columns :=
  ((allRules m).flatMap (fun r => r.premises ++ r.conclusions)).filterMap fun p =>
    if p.name == "Fr" then none else
    let secret : Option Nat := match p.name with
      | "Ltk_Sym" => some 2
      | "St_1_UE" | "St_2_UE" | "St_3_UE" => some 5
      | "St_1_HN" | "St_2_HN" => some (if m == .cp then 4 else 6)
      | _ => none
    some (p.name,(List.range p.args.length).filter fun i => some i != secret)

private def extra (m : Variant) (r : Rule) (x : Var) := independent "Subscribe" r x ||
  (r.name == register.name && [⟨"supi",.fresh⟩,⟨"sqn_root",.fresh⟩,⟨"User_info_remote",.fresh⟩].contains x) ||
  (r.name == release.name && x == ⟨"k",.fresh⟩) ||
  (m == .up && r.name == Variant.up.theory.rules[21].name && x == ⟨"UP_PRUKID",.msg⟩)

private theorem checked (m : Variant) : (allRules m).all (checkedUsing (publicColumns m) (extra m)) = true := by
  cases m <;> decide +kernel

abbrev KeyLeaked (m : Variant) (ex : m.Exe) (sub key : M) :=
  ∃ t, ex.trace.actionOccursAt (row "Rev" [m.cls sub,m.cls (pair (lit "k") key)]) t

/-- Public use of the registered subscriber's long-term symmetric key implies
the corresponding disclosure event. Other subscriptions may disclose freely. -/
theorem keyPrivate {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)
    {i j r σ τ} (enrolled : Execution.Fired m.theory ex j register τ) (fire : Execution.Fired m.theory ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "K")
    (known : (p.inst m.equations σ).args[0]? = some (m.cls (fr τ "k"))) :
    KeyLeaked m ex (fr τ "supi") (fr τ "k") := by
  classical
  apply Classical.byContradiction
  intro absent
  obtain ⟨tag,hTag⟩ := enrolled.sorted ⟨"k",.fresh⟩
  change fr τ "k" = .fresh tag at hTag
  have clean : m.theory.protocolAndDeductionRules.all (fun r => r.conclusions.all (·.name != "Fr")) = true := by cases m <;> decide +kernel
  have used : row "Fr" [m.cls (fr τ "k")] ∈ (register.inst m.equations τ).premises :=
    List.mem_map_of_mem (f := Fact.inst m.equations τ) (List.getElem_mem (l := register.premises) (n := 1) (by decide))
  have allocated := (enrolled.allocated_iff valid clean used "Subscribe").mpr ⟨register.actions[0],List.getElem_mem ..,rfl⟩
  rw [hTag] at allocated
  have basis : ∀ e ∈ m.equations, e ∈ Exposure.equations := by cases m <;> decide +kernel
  have ok := respects basis tag
  have safe := safePremiseBefore ok (publicColumns m) (extra m) (checked m) valid (cutoff := i) (by
    intro k s ρ lt step member x allow
    simp only [extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at allow
    rcases allow with ((ind | ⟨label,hx⟩) | ⟨label,rfl⟩) | ⟨⟨rfl,label⟩,rfl⟩
    · exact clearIndependentAllocation valid clean allocated step ind
    · have h : s ∈ (allRules m).filter (·.name == register.name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr label⟩
      have names : (allRules m).filter (·.name == register.name) = [register] := by cases m <;> rfl
      obtain rfl := List.mem_singleton.mp (names ▸ h)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl
      all_goals
        apply clear_of_separate_fresh (step.firingAt valid) _ rfl
        rw [← hTag]
      · exact step.separateSlots enrolled valid clean (.var ⟨"k",.fresh⟩) (.var ⟨"supi",.fresh⟩) 1 rfl (by decide)
      · exact step.separateSlots enrolled valid clean (.var ⟨"k",.fresh⟩) (.var ⟨"sqn_root",.fresh⟩) 1 rfl (by decide)
      · exact step.separateSlots enrolled valid clean (.var ⟨"k",.fresh⟩) (.var ⟨"User_info_remote",.fresh⟩) 1 rfl (by decide)
    · have h : s ∈ (allRules m).filter (·.name == release.name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr label⟩
      have names : (allRules m).filter (·.name == release.name) = [release] := by cases m <;> rfl
      obtain rfl := List.mem_singleton.mp (names ▸ h)
      obtain ⟨ep,he,π,u,_,reg,eq⟩ := step.origin valid release.premises[0] (List.getElem_mem ..)
      have ids : m.theory.producers "Ltk_Sym" = [(register,register.conclusions[0])] := by cases m <;> rfl
      obtain rfl := List.mem_singleton.mp (ids ▸ he)
      have args := congrArg (fun f : GFact FV PV m.equations => f.args) eq
      apply clear_of_separate_fresh (step.firingAt valid) _ rfl
      rw [← hTag]
      intro same
      have key : m.cls (fr π "k") = m.cls (fr τ "k") := (Option.some.inj (col args 2)).trans same
      have both := reg.sameAllocation enrolled valid clean key (List.getElem_mem (n := 1) (by change 1 < 5; decide)) used
      have sub := congrArg (fun g : GroundRuleInstance FV PV m.equations => g.actions[0]?.bind fun (a : GFact FV PV m.equations) => a.args[0]?) both
      have id : m.cls (fr ρ "supi") = m.cls (fr τ "supi") := (Option.some.inj (col args 0)).symm.trans (Option.some.inj sub)
      have payload : m.cls (pair (lit "k") (fr ρ "k")) = m.cls (pair (lit "k") (fr τ "k")) := pairClassCong rfl same
      apply absent
      refine ⟨((k+1 : Nat) : Rat),?_⟩
      rw [← id,← payload]
      exact (step.firingAt valid).action release.actions[0] (List.getElem_mem ..)
    · have h : s ∈ (allRules .up).filter (·.name == Variant.up.theory.rules[21].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr label⟩
      · change s ∈ [Variant.up.theory.rules[21]] at h
        obtain rfl := List.mem_singleton.mp h
        let r := Variant.up.theory.rules[21]
        obtain ⟨ep,he,π,u,_,alloc,eq⟩ := step.origin valid r.premises[6] (List.getElem_mem ..)
        change ep ∈ [(freshRule,freshRule.conclusions[0])] at he
        obtain rfl := List.mem_singleton.mp he
        have freshId : Variant.up.cls (fr π "x") = Variant.up.cls (v ρ "UP_PRUKID") :=
          Option.some.inj (col (congrArg (fun f : GFact FV PV Variant.up.equations => f.args) eq) 0)
        have dis := step.separateByAction enrolled valid clean (.var ⟨"UP_PRUKID",.msg⟩) (.var ⟨"k",.fresh⟩)
          (List.getElem_mem (n := 6) (by decide)) (List.getElem_mem (n := 1) (by decide)) "Subscribe" (by decide) (by decide)
        change (model tag).onClass ok (Variant.up.cls (v ρ "UP_PRUKID")) = _
        rw [← freshId]
        exact clear_of_separate_fresh (alloc.firingAt valid) _ rfl tag (hTag ▸ fun eq => dis (freshId.symm.trans eq)))
    fire (Nat.le_refl _) p mem
  have chosen : m.cls (fr τ "k") ∈ select (publicColumns m) (p.inst m.equations σ) := by
    change _ ∈ (((publicColumns m).lookup p.name).getD []).filterMap _
    rw [name]
    have cols : (publicColumns m).lookup "K" = some [0] := by cases m <;> decide +kernel
    rw [cols]
    exact List.mem_filterMap.mpr ⟨0,List.mem_singleton_self _,known⟩
  have bit := congrFun (safe _ chosen) []
  rw [hTag] at bit
  exact Bool.noConfusion (show true = false from (decide_eq_true (rfl : tag = tag)).symm.trans bit)

end CorpusLarge.Prose
