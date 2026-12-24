import Distribution.examples.fm24_cardpayments.Shared.Cryptograms.CardCryptogramRegistration
import TamarinDyLean.ProtocolProofs.ExposureBefore
import TamarinDyLean.ProtocolProofs.AllocationSlots

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety Exposure
set_option maxHeartbeats 6000000

private def publicFields : Columns := [("AIP",[1]),
  ("ATC",[0]),
  ("Card_Ready_For_Cryptogram_C8",[1]),
  ("Card_Responded_To_ERRD_C8",[1]),
  ("Card_Responded_To_GPO_C8",[1]),
  ("CertIssuer",[1]),
  ("ECCPrivKeyCard",[0,1]),
  ("In",[0]),
  ("K",[0]),
  ("LtkCA",[1]),
  ("LtkIssuer",[1]),
  ("Out",[0]),
  ("Protected_Records",[1]),
  ("Set_Records_C8",[0,1,3]),
  ("Terminal_May_Compromise",[1]),
  ("Terminal_Ready_For_Cryptogram_C8",[6]),
  ("Terminal_Sent_ERRD_C8",[7]),
  ("Terminal_Sent_ReadRecord_C8",[7]),
  ("Unprotected_Records",[1])]

private def separate (r : Rule) (x : Var) :=
  independent "SecretMK" r x ||
  (r.name == R[12].name && ([⟨"PAN",.fresh⟩,⟨"expDate",.fresh⟩] : List Var).contains x) ||
  (r.name == R[8].name && x == ⟨"MK",.fresh⟩)

private theorem checked : (allRules ++ [freshRule]).all (checkedUsing publicFields separate) = true := by decide +kernel

/-- Until a card is compromised the intruder cannot supply its freshly allocated master key. -/
theorem hiddenMaster {ex : Exe} (valid : Valid ex) (owner : Registration ex)
    (quiet : ¬ Seen ex "Compromise" [owner.pan])
    {i r σ} (fire : Fire ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (name : p.name = "K") (known : (p.inst E σ).args[0]? = some owner.master) : False := by
  obtain ⟨tag,hTag⟩ := owner.fire.sorted ⟨"MK",.fresh⟩
  change F owner.subst "MK" = .fresh tag at hTag
  have slot := List.mem_map_of_mem (f := Fact.inst E owner.subst) (List.getElem_mem (l := R[12].premises) (n := 2) (by decide))
  have allocated := (owner.fire.allocated_iff valid cleanFresh slot "SecretMK").mpr
    ⟨R[12].actions[2],List.getElem_mem ..,rfl⟩
  change Execution.AllocatedAt ex "SecretMK" (cls (F owner.subst "MK")) at allocated
  rw [hTag] at allocated
  let ok := respects (E := E) (by decide +kernel) tag
  have safe := safePremiseBefore ok publicFields separate checked valid (cutoff := i) (by
    intro k s τ _ step member x allow
    simp only [separate,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at allow
    rcases allow with (ind | ⟨ruleName,fresh⟩) | ⟨ruleName,rfl⟩
    · exact clearIndependentAllocation valid cleanFresh allocated step ind
    · have h : s ∈ (allRules ++ [freshRule]).filter (·.name == R[12].name) :=
        List.mem_filter.mpr ⟨member,beq_iff_eq.mpr ruleName⟩
      change s ∈ [R[12]] at h
      obtain rfl := List.mem_singleton.mp h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at fresh
      rcases fresh with rfl | rfl
      all_goals
        apply clear_of_separate_fresh (step.firingAt valid) _ rfl
        rw [← hTag]
      · exact step.separateSlots owner.fire valid cleanFresh (.var ⟨"MK",.fresh⟩) (.var ⟨"PAN",.fresh⟩) 2 rfl (by decide)
      · exact step.separateSlots owner.fire valid cleanFresh (.var ⟨"MK",.fresh⟩) (.var ⟨"expDate",.fresh⟩) 2 rfl (by decide)
    · have h : s ∈ (allRules ++ [freshRule]).filter (·.name == R[8].name) :=
        List.mem_filter.mpr ⟨member,beq_iff_eq.mpr ruleName⟩
      change s ∈ [R[8]] at h
      obtain rfl := List.mem_singleton.mp h
      obtain ⟨a,pan,mk⟩ := registeredKey valid step R[8].premises[1] (List.getElem_mem ..)
        (cls (F τ "PAN")) (cls (F τ "MK")) rfl rfl
      apply clear_of_separate_fresh (step.firingAt valid) _ rfl
      intro eq
      have key : a.master = owner.master := mk.trans (eq.trans (congrArg cls hTag).symm)
      have same := (agreeByMaster valid key).1
      apply quiet
      rw [← same,pan]
      exact ⟨tick k,(step.firingAt valid).action R[8].actions[1] (List.getElem_mem ..)⟩) fire (Nat.le_refl _) p mem
  have pick : owner.master ∈ select publicFields (p.inst E σ) := by
    change _ ∈ ((publicFields.lookup p.name).getD []).filterMap _
    rw [name,show publicFields.lookup "K" = some [0] by decide +kernel]
    exact List.mem_filterMap.mpr ⟨0,List.mem_singleton_self _,known⟩
  have bit := congrFun (safe _ pick) []
  change (model tag).eval (F owner.subst "MK") [] = false at bit
  rw [hTag] at bit
  exact Bool.noConfusion (show true = false from (decide_eq_true (rfl : tag = tag)).symm.trans bit)

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
