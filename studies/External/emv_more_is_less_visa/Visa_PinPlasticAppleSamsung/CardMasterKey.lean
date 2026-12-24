import External.emv_more_is_less_visa.Visa_PinPlasticAppleSamsung.CardAccounts
import TamarinDyLean.ProtocolProofs.AllocationSeparation

namespace Visa_PinPlasticAppleSamsung.CardMasterKey
open Tamarin.Semantics GroundExecution CardAccounts Exposure
set_option maxHeartbeats 6000000

abbrev Quiet (ex : Exe) (account : Q) := ¬ ∃ t, ex.trace.actionOccursAt (row "Compromise" [account]) t

def columns (hide : List (String × Nat)) : Columns :=
  (rules.flatMap (fun r => r.premises ++ r.conclusions)).map fun p =>
    (p.name,(List.range p.args.length).filter fun n => !hide.contains (p.name,n))
private def cols := columns [("Fr",0),("PaymentDevice",4)]
private def extra (r : Rule) (x : Var) :=
  independent "DeviceCreated" r x || (r.name == R[5].name && ([⟨"Track2",.fresh⟩,⟨"privkCard",.fresh⟩,⟨"PIN",.fresh⟩] : List Var).contains x) || (r.name == R[7].name && x == ⟨"KM",.msg⟩)

private theorem checked : rules.all (checkedUsing cols extra) = true := by decide +kernel

theorem privateKey {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {owner}
    (issued : Issued ex owner) (quiet : Quiet ex (cls (fr owner "Track2")))
    {i r σ} (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (name : p.name = "K") (known : (p.inst E σ).args[0]? = some (cls (fr owner "KM"))) : False := by
  obtain ⟨j,created⟩ := issued.origin
  obtain ⟨tag,hTag⟩ := created.sorted ⟨"KM",.fresh⟩
  change fr owner "KM" = .fresh tag at hTag
  have slot := List.mem_map_of_mem (f := Fact.inst E owner) (List.getElem_mem (l := R[5].premises) (n := 4) (by decide))
  have allocated := (created.allocated_iff valid cleanFresh slot "DeviceCreated").mpr
    ⟨R[5].actions[1],List.getElem_mem ..,rfl⟩
  change Execution.AllocatedAt ex "DeviceCreated" (cls (fr owner "KM")) at allocated
  rw [hTag] at allocated
  let ok := respects (E := E) (by decide +kernel) tag
  have safe := safePremiseBefore ok cols extra checked valid (cutoff := i) (by
    intro k s τ _ step member x allow
    simp only [extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at allow
    rcases allow with (ind | ⟨ruleName,fresh⟩) | ⟨ruleName,rfl⟩
    · exact clearIndependentAllocation valid cleanFresh allocated step ind
    · have h : s ∈ rules.filter (·.name == R[5].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr ruleName⟩
      change s ∈ [R[5]] at h
      obtain rfl := List.mem_singleton.mp h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at fresh
      rcases fresh with rfl | rfl | rfl
      all_goals
        apply clear_of_separate_fresh (step.firingAt valid) _ rfl
        rw [← hTag]
      · exact step.separateSlots created valid cleanFresh (.var ⟨"KM",.fresh⟩) (.var ⟨"Track2",.fresh⟩) 4 rfl (by decide)
      · exact step.separateSlots created valid cleanFresh (.var ⟨"KM",.fresh⟩) (.var ⟨"privkCard",.fresh⟩) 4 rfl (by decide)
      · exact step.separateSlots created valid cleanFresh (.var ⟨"KM",.fresh⟩) (.var ⟨"PIN",.fresh⟩) 4 rfl (by decide)
    · have h : s ∈ rules.filter (·.name == R[7].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr ruleName⟩
      change s ∈ [R[7]] at h
      obtain rfl := List.mem_singleton.mp h
      obtain ⟨ρ,reg,link⟩ := device valid step R[7].premises[0] (List.getElem_mem ..) rfl
      have key : cls (fr ρ "KM") = cls (v τ "KM") := Option.some.inj (col link 4)
      have track : cls (fr ρ "Track2") = cls (v τ "Track2") := Option.some.inj (col link 2)
      obtain ⟨n,value⟩ := reg.origin.choose_spec.sorted ⟨"KM",.fresh⟩
      change fr ρ "KM" = .fresh n at value
      have different : n ≠ tag := by
        rintro rfl
        have eq := sameCard valid reg issued (Or.inl (congrArg cls (value.trans hTag.symm)))
        have same : cls (fr ρ "Track2") = cls (fr owner "Track2") := Option.some.inj (col eq 2)
        apply quiet
        rw [← same,track]
        exact ⟨_,(step.firingAt valid).action R[7].actions[0] (List.getElem_mem ..)⟩
      change (model tag).onClass ok (cls (v τ "KM")) = clear
      rw [← key,value]
      change (fun _ => decide (n = tag)) = clear
      funext path
      exact decide_eq_false different) fire (Nat.le_refl _) p mem
  have pick : cls (fr owner "KM") ∈ select cols (p.inst E σ) := by
    change _ ∈ ((cols.lookup p.name).getD []).filterMap _
    rw [name,show cols.lookup "K" = some [0] by decide +kernel]
    exact List.mem_filterMap.mpr ⟨0,List.mem_singleton_self _,known⟩
  have bit := congrFun (safe _ pick) []
  rw [hTag] at bit
  exact Bool.noConfusion (show true = false from (decide_eq_true (rfl : tag = tag)).symm.trans bit)

end Visa_PinPlasticAppleSamsung.CardMasterKey
