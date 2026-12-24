import Distribution.examples.fm24_cardpayments.Shared.Cryptograms.CardCryptogramMasterKey

namespace C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
open Tamarin.Semantics IssuerSafety Exposure
set_option maxHeartbeats 6000000

private def publicColumns : Columns := [
  ("AIP",[1]),("ATC",[0]),("Card_Ready_For_Cryptogram_C8",[1]),("Card_Responded_To_ERRD_C8",[1]),
  ("Card_Responded_To_GPO_C8",[1]),("CertIssuer",[1]),("ECCPrivKeyCard",[0,1]),("In",[0]),
  ("K",[0]),("LtkCA",[1]),("LtkIssuer",[1]),("Out",[0]),("Protected_Records",[1]),
  ("Set_Records_C8",[0,1,3]),("Shk",[1]),("Terminal_May_Compromise",[1]),
  ("Terminal_Ready_For_Cryptogram_C8",[6]),("Terminal_Sent_ERRD_C8",[7]),
  ("Terminal_Sent_ReadRecord_C8",[7]),("Unprotected_Records",[1])]

private def allocated (r : Rule) (v : Var) := v.sort == .fresh && r.premises.contains ⟨"Fr",false,[.var v]⟩

private theorem forwardOnly : (allRules ++ [freshRule]).all (checkedUsing publicColumns allocated) = true := by decide +kernel

/-- A nonce visibly carried in a network pair was already allocated before
the input. This also covers intruder deductions and the model's disclosure rules. -/
theorem nonceBeforeInput {ex n i r s σ τ} (valid : Valid ex) (origin : Fire ex n r σ) (receive : Fire ex i s τ)
    (v : Var) (sort : v.sort = .fresh) (new : (⟨"Fr",false,[.var v]⟩ : Fact TheoryTerm) ∈ r.premises)
    (p : Fact TheoryTerm) (mem : p ∈ s.premises) (name : p.name = "In") (a b : M)
    (payload : (p.inst E τ).args[0]? = some (cls (tuple a b)))
    (hit : cls a = cls (σ v) ∨ cls b = cls (σ v)) : n < i := by
  apply Classical.byContradiction
  intro no
  have bound : i ≤ n := by omega
  have sorted := origin.sorted v
  rw [sort] at sorted
  obtain ⟨tag,hTag⟩ := sorted
  let ok := respects (E := E) (by decide +kernel) tag
  have input := safePremiseBefore ok publicColumns allocated forwardOnly valid (cutoff := i) (by
    intro k q γ lt step _ w allowed
    simp only [allocated,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at allowed
    apply clear_of_separate_fresh (step.firingAt valid) w allowed.1
    intro same
    have eq : cls (γ w) = cls (σ v) := hTag ▸ same
    have left : row "Fr" [cls (γ w)] ∈ (ex.seq[k]'step.within).1.premises := step.same ▸
      List.mem_map_of_mem (f := Fact.inst E γ) allowed.2
    have right : row "Fr" [cls (σ v)] ∈ (ex.seq[n]'origin.within).1.premises := origin.same ▸
      List.mem_map_of_mem (f := Fact.inst E σ) new
    rw [eq] at left
    have ix := freshUnique valid _ step.within origin.within left right
    omega) receive (Nat.le_refl _) p mem
  have pick : cls (tuple a b) ∈ select publicColumns (p.inst E τ) := by
    change _ ∈ ((publicColumns.lookup p.name).getD []).filterMap _
    rw [name,show publicColumns.lookup "In" = some [0] by decide +kernel]
    exact List.mem_filterMap.mpr ⟨0,List.mem_singleton_self _,payload⟩
  have clear := input _ pick
  have marked {m : M} (eq : cls m = cls (σ v)) : (model tag).eval m [] = true := by
    have e := congrFun ((model tag).sound ok (Msg.cls_eq_iff.mp eq)) []
    rw [hTag] at e
    exact e.trans (decide_eq_true rfl)
  rcases hit with h | h
  · exact Bool.noConfusion ((marked h).symm.trans (congrFun clear [false]))
  · exact Bool.noConfusion ((marked h).symm.trans (congrFun clear [true]))

end C8_LocalAuth_CopyIAD_NoCVM_Low.CardAuthentication
