import External._5g_eap_tls.pk_ausf_source.SessionKeyBudget
import TamarinDyLean.ProtocolProofs.ExposureBefore
import TamarinDyLean.ProtocolProofs.AllocationSeparation

namespace «5G_EAP_TLS».InfrastructureKeys
open Tamarin.Semantics Exposure «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

inductive Issuer | ca | ausf | udm
abbrev Issuer.rule : Issuer → Rule | .ca => R[3] | .ausf => R[5] | .udm => R[8]
abbrev Issuer.secret : Issuer → String | .ca => "sk_CA" | .ausf => "sk_AUSF" | .udm => "sk_UDM"
private abbrev Issuer.marker : Issuer → String | .ca => "OnlyOnce" | .ausf => "Source_Pk" | .udm => "UDM_ID"

private def cols : Columns := [("AUSF",[0,2]),("In",[0]),("In_S",[3]),("Init_AUSF",[2]),("Init_SEAF",[1]),
  ("K",[0]),("Ltk_UE",[1,2]),("Out",[0]),("Out_S",[3]),("SEAF",[0,1]),("Sec",[3]),("St_1_AUSF",[1,4]),
  ("St_1_SEAF",[1]),("St_1_UE",[1,4]),("St_2_AUSF",[1,4,8]),("St_2_SEAF",[1]),("St_2_UE",[1,4]),
  ("St_3_AUSF",[9]),("St_3_SEAF",[1]),("St_4_AUSF",[8,9]),("St_4_SEAF",[1]),("St_5_AUSF",[9]),
  ("St_5_SEAF",[1]),("St_6_SEAF",[1]),("St_7_SEAF",[1]),("UE",[0,1,4,5]),("UE_UDM",[0])]

private theorem checked (owner : Issuer) :
    (T.protocolAndDeductionRules ++ [freshRule]).all (Exposure.checked cols owner.marker) = true := by
  cases owner <;> decide +kernel

abbrev key (owner : Issuer) (σ : GSubst FV PV) := σ ⟨owner.secret,.fresh⟩

theorem privateAt {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules)
    (owner : Issuer) {i j r σ τ} (issued : Execution.Fired T ex j owner.rule τ) (fire : Execution.Fired T ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "K") {m : Q} (field : (p.inst E σ).args[0]? = some m) :
    m ≠ cls (key owner τ) := by
  intro same
  obtain ⟨tag,hTag⟩ := issued.sorted ⟨owner.secret,.fresh⟩
  change key owner τ = .fresh tag at hTag
  have allocated (x : Issuer) {u π} (src : Execution.Fired T ex u x.rule π) : ex.AllocatedAt x.marker (cls (key x π)) := by
    cases x <;> apply (src.allocated_iff valid (by decide +kernel) (List.mem_map_of_mem (f := Fact.inst E π)
      (List.getElem_mem (n := 0) (by decide))) _).mpr <;> exact ⟨_,List.getElem_mem (n := 0) (by decide),rfl⟩
  have source := allocated owner issued
  rw [hTag] at source
  have ok := respects (by decide +kernel : ∀ e ∈ E, e ∈ equations) tag
  have safe := safePremiseBefore ok cols (independent owner.marker) (checked owner) valid
    (fun _ f _ _ h => clearIndependentAllocation valid (by decide +kernel) source f h) fire (Nat.le_refl _) p mem
  have chosen : m ∈ select cols (p.inst E σ) := by
    change m ∈ ((cols.lookup p.name).getD []).filterMap (fun n => (p.inst E σ).args[n]?)
    rw [name]
    exact List.mem_filterMap.mpr ⟨0,List.mem_singleton_self _,field⟩
  have bit := congrFun (safe _ chosen) []
  rw [same,hTag] at bit
  exact Bool.noConfusion (show true = false from (decide_eq_true (rfl : tag = tag)).symm.trans bit)

end «5G_EAP_TLS».InfrastructureKeys
