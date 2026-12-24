import External._5g_eap_tls.pk_ausf_source.SessionKeyOrigin
import TamarinDyLean.ProtocolProofs.ExposureBefore
import TamarinDyLean.ProtocolProofs.AllocationSlots
import TamarinDyLean.ProtocolProofs.AllocationSeparation

namespace «5G_EAP_TLS».SubscriberRequest
open Tamarin.Semantics Exposure «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
abbrev fresh (σ : GSubst FV PV) (s : String) := σ ⟨s,.fresh⟩

private def cols : Columns := [("AUSF",[2]),("In",[0]),("In_S",[3]),("Init_AUSF",[2]),("Init_SEAF",[1]),
  ("K",[0]),("Ltk_UE",[2]),("Out",[0]),("Out_S",[3]),("SEAF",[0,1]),("Sec",[3]),("St_1_AUSF",[4]),
  ("St_1_SEAF",[1]),("St_1_UE",[1,4]),("St_2_AUSF",[4,8]),("St_2_SEAF",[1]),("St_2_UE",[1,4]),
  ("St_3_AUSF",[9]),("St_3_SEAF",[1]),("St_4_AUSF",[8,9]),("St_4_SEAF",[1]),("St_5_AUSF",[9]),
  ("St_5_SEAF",[1]),("St_6_SEAF",[1]),("St_7_SEAF",[1]),("UE",[0,4,5]),("UE_UDM",[0])]

private def extra (r : Rule) (x : Var) := independent "UE_Init" r x || (r.name == R[4].name && x == ⟨"sk_UE",.fresh⟩) ||
  (r.name == R[2].name && x == ⟨"supi",.msg⟩) || (r.name == R[12].name && x == ⟨"supi",.msg⟩)

private theorem checked : (T.protocolAndDeductionRules ++ [freshRule]).all (checkedUsing cols extra) = true := by decide +kernel

private theorem ok (tag : Nat) : (model tag).Respects E :=
  respects (fun e he => List.all_eq_true.mp (by decide +kernel : E.all (fun e => equations.contains e) = true) e he |> List.contains_iff_mem.mp) tag

abbrev Started (ex : Exe) (rule : Rule) (sub : Q) :=
  ∃ i σ, Execution.Fired T ex i rule σ ∧ cls (v σ "supi") = sub

private theorem clearOther {n k : Nat} {m : M} (h : cls m = cls (.fresh n)) (ne : cls m ≠ cls (.fresh k)) :
    (model k).eval m = clear := by
  have diff : n ≠ k := fun eq => ne (eq ▸ h)
  change (model k).onClass (ok k) (cls m) = _
  rw [h]
  change (fun _ : List Bool => decide (n = k)) = clear
  funext p
  exact decide_eq_false diff

variable {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)

include valid in
theorem enrollment {i σ} (use : Execution.Fired T ex i R[15] σ) :
    ∃ j τ, Execution.Fired T ex j R[11] τ ∧ cls (fresh τ "supi") = cls (v σ "supi") ∧
      cls (τ ⟨"idUDM",.pub⟩) = cls (v σ "idUDM") := by
  obtain ⟨ep,he,τ,j,_,registered,eq⟩ := use.origin valid R[15].premises[2] (List.getElem_mem ..)
  change ep ∈ [(R[11],R[11].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have args := congrArg (fun f : GFact FV PV E => f.args) eq
  exact ⟨j,τ,registered,Option.some.inj (col args 2),Option.some.inj (col args 1)⟩

include valid in
theorem handset {i σ} (send : Execution.Fired T ex i R[12] σ) :
    ∃ j τ, Execution.Fired T ex j R[11] τ ∧ cls (fresh τ "supi") = cls (v σ "supi") ∧
      cls (τ ⟨"idUDM",.pub⟩) = cls (v σ "idUDM") := by
  obtain ⟨ep,he,τ,j,_,registered,eq⟩ := send.origin valid R[12].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[11],R[11].conclusions[1])] at he
  obtain rfl := List.mem_singleton.mp he
  have args := congrArg (fun f : GFact FV PV E => f.args) eq
  exact ⟨j,τ,registered,Option.some.inj (col args 1),Option.some.inj (col args 5)⟩

include valid in
theorem origin {i σ} (use : Execution.Fired T ex i R[15] σ) :
    Started ex R[12] (cls (v σ "supi")) ∨ Started ex R[2] (cls (v σ "supi")) := by
  classical
  by_cases send : Started ex R[12] (cls (v σ "supi"))
  · exact Or.inl send
  by_cases leak : Started ex R[2] (cls (v σ "supi"))
  · exact Or.inr leak
  obtain ⟨j,τ,reg,sub,_⟩ := enrollment valid use
  obtain ⟨ep,he,ρ,k,_,made,eq⟩ := reg.origin valid R[11].premises[0] (List.getElem_mem ..)
  change ep ∈ [(R[4],R[4].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  have registered : cls (fresh ρ "supi") = cls (fresh τ "supi") := Option.some.inj (col (congrArg (fun f : GFact FV PV E => f.args) eq) 1)
  obtain ⟨tag,hTag⟩ := made.sorted ⟨"supi",.fresh⟩
  change fresh ρ "supi" = .fresh tag at hTag
  have ident : cls (v σ "supi") = cls (.fresh tag) := (registered.trans sub).symm.trans (congrArg cls hTag)
  have used : row "Fr" [cls (fresh ρ "supi")] ∈ (R[4].inst E ρ).premises :=
    List.mem_map_of_mem (f := Fact.inst E ρ) (List.getElem_mem (l := R[4].premises) (n := 0) (by decide))
  have allocated := (made.allocated_iff valid (by decide +kernel) used "UE_Init").mpr ⟨R[4].actions[0],List.getElem_mem ..,rfl⟩
  rw [hTag] at allocated
  have safe := safePremiseBefore (ok tag) cols extra checked valid (cutoff := i) (by
    intro l r κ lt fire member x h
    simp only [extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    rcases h with ((ind | ⟨name,rfl⟩) | ⟨name,rfl⟩) | ⟨name,rfl⟩
    · exact clearIndependentAllocation valid (by decide +kernel) allocated fire ind
    · have only : r ∈ (T.protocolAndDeductionRules ++ [freshRule]).filter (·.name == R[4].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
      change r ∈ [R[4]] at only
      obtain rfl := List.mem_singleton.mp only
      apply clear_of_separate_fresh (fire.firingAt valid) _ rfl
      rw [← hTag]
      exact fire.separateSlots made valid (by decide +kernel) (.var ⟨"supi",.fresh⟩) (.var ⟨"sk_UE",.fresh⟩) 0 rfl (by decide)
    · have only : r ∈ (T.protocolAndDeductionRules ++ [freshRule]).filter (·.name == R[2].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
      change r ∈ [R[2]] at only
      obtain rfl := List.mem_singleton.mp only
      obtain ⟨ep,he,π,u,_,enroll,eq⟩ := fire.origin valid R[2].premises[0] (List.getElem_mem ..)
      change ep ∈ [(R[4],R[4].conclusions[0])] at he
      obtain rfl := List.mem_singleton.mp he
      obtain ⟨n,value⟩ := enroll.sorted ⟨"supi",.fresh⟩
      have family : cls (fresh π "supi") = cls (v κ "supi") := Option.some.inj (col (congrArg (fun f : GFact FV PV E => f.args) eq) 1)
      exact clearOther (family.symm.trans (congrArg cls value)) (fun same => leak ⟨l,κ,fire,same.trans ident.symm⟩)
    · have only : r ∈ (T.protocolAndDeductionRules ++ [freshRule]).filter (·.name == R[12].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
      change r ∈ [R[12]] at only
      obtain rfl := List.mem_singleton.mp only
      obtain ⟨_,π,enroll,family,_⟩ := handset valid fire
      obtain ⟨n,value⟩ := enroll.sorted ⟨"supi",.fresh⟩
      exact clearOther (family.symm.trans (congrArg cls value)) (fun same => send ⟨l,κ,fire,same.trans ident.symm⟩))
    use (Nat.le_refl _) R[15].premises[4] (List.getElem_mem ..)
  let msg := R[15].premises[4].args[3].inst σ
  have clearMsg := safe (cls msg) (List.mem_singleton_self _)
  have bit := congrFun clearMsg [true,false,false]
  change (model tag).eval (v σ "supi") [] = false at bit
  change (model tag).onClass (ok tag) (cls (v σ "supi")) [] = false at bit
  rw [ident] at bit
  exact False.elim (Bool.noConfusion (show true = false from (decide_eq_true (rfl : tag = tag)).symm.trans bit))

end «5G_EAP_TLS».SubscriberRequest
