import External._5g_eap_tls.pk_ausf_source.SubscriberRequest

namespace «5G_EAP_TLS».HandsetSigningKey
open Tamarin.Semantics Exposure «5G_EAP_TLS».Channel «5G_EAP_TLS».SessionKeyBudget «5G_EAP_TLS».SessionKeyOrigin «5G_EAP_TLS».SubscriberRequest
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private def cols : Columns := [("AUSF",[0,2]),("In",[0]),("In_S",[3]),("Init_AUSF",[2]),("Init_SEAF",[1]),
  ("K",[0]),("Ltk_UE",[1]),("Out",[0]),("Out_S",[3]),("SEAF",[0,1]),("Sec",[3]),("St_1_AUSF",[1,4]),
  ("St_1_SEAF",[1]),("St_1_UE",[4]),("St_2_AUSF",[1,4,8]),("St_2_SEAF",[1]),("St_2_UE",[4]),
  ("St_3_AUSF",[9]),("St_3_SEAF",[1]),("St_4_AUSF",[8,9]),("St_4_SEAF",[1]),("St_5_AUSF",[9]),
  ("St_5_SEAF",[1]),("St_6_SEAF",[1]),("St_7_SEAF",[1]),("UE",[1,4,5]),("UE_UDM",[0])]

private def extra (r : Rule) (x : Var) := independent "UE_Init" r x ||
  (r.name == R[4].name && x == ⟨"supi",.fresh⟩) || (r.name == R[2].name && x == ⟨"ltk",.msg⟩)

/-- Public use of a handset signing key requires an earlier reveal for the
subscriber identifier allocated in the same registration. -/
theorem revealBothBefore {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j r σ τ}
    (registered : Execution.Fired T ex j R[4] τ) (fire : Execution.Fired T ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "K")
    (known : (p.inst E σ).args[0]? = some (cls (fresh τ "sk_UE"))) :
    ∃ k, k < i ∧ ex.trace.actionOccursAt (row "Reveal" [cls (pair (lit "UE") (fresh τ "supi"))]) ((k+1 : Nat) : Rat) ∧
      ex.trace.actionOccursAt (row "Reveal" [cls (pair (lit "UE") (τ ⟨"idUE",.pub⟩))]) ((k+1 : Nat) : Rat) := by
  classical
  apply Classical.byContradiction
  intro absent
  obtain ⟨tag,hTag⟩ := registered.sorted ⟨"sk_UE",.fresh⟩
  change fresh τ "sk_UE" = .fresh tag at hTag
  have used : row "Fr" [cls (fresh τ "sk_UE")] ∈ (R[4].inst E τ).premises :=
    List.mem_map_of_mem (f := Fact.inst E τ) (List.getElem_mem (l := R[4].premises) (n := 1) (by decide))
  have allocated := (registered.allocated_iff valid (by decide +kernel) used "UE_Init").mpr ⟨R[4].actions[0],List.getElem_mem ..,rfl⟩
  rw [hTag] at allocated
  have ok := respects (by decide +kernel : ∀ e ∈ E, e ∈ equations) tag
  have safe := safePremiseBefore ok cols extra (by decide +kernel) valid (cutoff := i) (by
    intro k s ρ lt step member x allow
    simp only [extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at allow
    rcases allow with (ind | ⟨label,rfl⟩) | ⟨label,rfl⟩
    · exact clearIndependentAllocation valid (by decide +kernel) allocated step ind
    · have h : s ∈ (T.protocolAndDeductionRules ++ [freshRule]).filter (·.name == R[4].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr label⟩
      change s ∈ [R[4]] at h
      obtain rfl := List.mem_singleton.mp h
      apply clear_of_separate_fresh (step.firingAt valid) _ rfl
      rw [← hTag]
      exact step.separateSlots registered valid (by decide +kernel) (.var ⟨"sk_UE",.fresh⟩) (.var ⟨"supi",.fresh⟩) 1 rfl (by decide)
    · have h : s ∈ (T.protocolAndDeductionRules ++ [freshRule]).filter (·.name == R[2].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr label⟩
      change s ∈ [R[2]] at h
      obtain rfl := List.mem_singleton.mp h
      obtain ⟨ep,he,π,u,_,enroll,eq⟩ := step.origin valid R[2].premises[0] (List.getElem_mem ..)
      change ep ∈ [(R[4],R[4].conclusions[0])] at he
      obtain rfl := List.mem_singleton.mp he
      have args := congrArg (fun f : GFact FV PV E => f.args) eq
      have sk : cls (fresh π "sk_UE") = cls (v ρ "ltk") := Option.some.inj (col args 2)
      have dif : cls (fresh π "sk_UE") ≠ cls (fresh τ "sk_UE") := by
        intro same
        have facts := enroll.sameAllocation registered valid (by decide +kernel) same
          (List.mem_map_of_mem (f := Fact.inst E π) (List.getElem_mem (l := R[4].premises) (n := 1) (by decide))) used
        have sub := congrArg (fun g : GroundRuleInstance FV PV E => g.actions[0]?.bind (fun a => a.args[1]?)) facts
        have id : cls (v ρ "supi") = cls (fresh τ "supi") := (Option.some.inj (col args 1)).symm.trans (Option.some.inj sub)
        have reveal := (step.firingAt valid).action R[2].actions[0] (List.getElem_mem ..)
        change ex.trace.actionOccursAt (row "Reveal" [cls (pair (lit "UE") (v ρ "supi"))]) _ at reveal
        have payload : cls (pair (lit "UE") (v ρ "supi")) = cls (pair (lit "UE") (fresh τ "supi")) := pairClassCong rfl id
        rw [payload] at reveal
        have agent := congrArg (fun g : GroundRuleInstance FV PV E => g.actions[0]?.bind (fun a => a.args[0]?)) facts
        have who : cls (v ρ "idUE") = cls (τ ⟨"idUE",.pub⟩) := (Option.some.inj (col args 0)).symm.trans (Option.some.inj agent)
        have named := (step.firingAt valid).action R[2].actions[1] (List.getElem_mem ..)
        change ex.trace.actionOccursAt (row "Reveal" [cls (pair (lit "UE") (v ρ "idUE"))]) _ at named
        have nameEq : cls (pair (lit "UE") (v ρ "idUE")) = cls (pair (lit "UE") (τ ⟨"idUE",.pub⟩)) := pairClassCong rfl who
        rw [nameEq] at named
        exact absent ⟨k,lt,reveal,named⟩
      change (model tag).onClass ok (cls (v ρ "ltk")) = _
      rw [← sk]
      exact clear_of_separate_fresh (enroll.firingAt valid) ⟨"sk_UE",.fresh⟩ rfl tag (hTag ▸ dif))
    fire (Nat.le_refl _) p mem
  have chosen : cls (fresh τ "sk_UE") ∈ select cols (p.inst E σ) := by
    change _ ∈ ((cols.lookup p.name).getD []).filterMap (fun n => (p.inst E σ).args[n]?)
    rw [name]
    exact List.mem_filterMap.mpr ⟨0,List.mem_singleton_self _,known⟩
  have bit := congrFun (safe _ chosen) []
  rw [hTag] at bit
  exact Bool.noConfusion (show true = false from (decide_eq_true (rfl : tag = tag)).symm.trans bit)

theorem revealBefore {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i j r σ τ}
    (registered : Execution.Fired T ex j R[4] τ) (fire : Execution.Fired T ex i r σ)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "K")
    (known : (p.inst E σ).args[0]? = some (cls (fresh τ "sk_UE"))) :
    ∃ k, k < i ∧ ex.trace.actionOccursAt (row "Reveal" [cls (pair (lit "UE") (fresh τ "supi"))]) ((k+1 : Nat) : Rat) := by
  obtain ⟨k,lt,subscriber,_⟩ := revealBothBefore valid registered fire p mem name known
  exact ⟨k,lt,subscriber⟩

end «5G_EAP_TLS».HandsetSigningKey
