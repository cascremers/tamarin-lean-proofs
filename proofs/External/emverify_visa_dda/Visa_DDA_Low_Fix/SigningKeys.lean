import External.emverify_visa_dda.Visa_DDA_Low_Fix.SigningRegistration

namespace Visa_DDA_Low_Fix.SigningRegistration
open Tamarin.Semantics GroundExecution CorpusLarge.Visa Exposure
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

private def Issuer.release : Issuer → Rule
  | .ca => R[7] | .bank => R[8] | .mastercard | .visa => R[9]
private def cols (a : Issuer) := columns m [("Fr",0),(a.relation,1)]
private abbrev slotOf (x : Var) : Fact TheoryTerm := ⟨"Fr",false,[.var x]⟩
private def extra (a : Issuer) (r : Rule) (x : Var) :=
  (x.sort == .fresh && r.premises.contains (slotOf x) &&
   (r.conclusions.map Fact.name != a.site.conclusions.map Fact.name ||
    decide ([slotOf x,freshSlot a.keyName].Sublist r.premises) ||
    decide ([freshSlot a.keyName,slotOf x].Sublist r.premises))) ||
  (r.name == a.release.name && x == ⟨a.keyName,.fresh⟩)

private theorem checked (a : Issuer) : (rules m).all (checkedUsing (cols a) (extra a)) = true := by
  cases a <;> decide +kernel

/-- Under the source compromise policy, knowledge of a registered signing key
requires a disclosure for the same principal, including when both card
enrollment rules and unrelated compromises occur in the execution. -/
theorem privateKey {ex : m.Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {a i σ}
    (issued : Execution.Fired T ex i (Issuer.site a) σ) (quiet : Clean m ex (cls (a.principal.inst σ)))
    {j r τ} (use : Execution.Fired T ex j r τ) (p : Fact TheoryTerm) (mem : p ∈ r.premises)
    (label : p.name = "K") (field : (p.inst E τ).args[0]? = some (cls (fr σ a.keyName))) : False := by
  obtain ⟨tag,hTag⟩ := issued.sorted ⟨a.keyName,.fresh⟩
  change fr σ a.keyName = .fresh tag at hTag
  have ok := respects (E := E) (by decide +kernel) tag
  have safe := safePremiseBefore ok (cols a) (extra a) (checked a) valid (cutoff := j) (by
    intro k s ρ _ step member x allow
    simp only [extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,List.contains_iff_mem,decide_eq_true_eq] at allow
    rcases allow with ⟨⟨sort,has⟩,other⟩ | ⟨name,rfl⟩
    · apply clear_of_separate_fresh (step.firingAt valid) x sort
      rw [← hTag]
      intro same
      have names := step.allocationConclusionNames issued valid (cleanFresh _) has (List.mem_of_getElem? a.atSlot) same
      rcases other with (diff | xy) | yx
      · exact diff names
      all_goals
        have h : s ∈ (rules m).filter (fun r => r.conclusions.map Fact.name == a.site.conclusions.map Fact.name) :=
          List.mem_filter.mpr ⟨member,beq_iff_eq.mpr names⟩
        have unique : (rules m).filter (fun r => r.conclusions.map Fact.name == a.site.conclusions.map Fact.name) = [a.site] := by cases a <;> rfl
        obtain rfl := List.mem_singleton.mp (unique ▸ h)
        apply step.separateSlots issued valid (cleanFresh _) (freshTerm a.keyName) (.var x) a.slot a.atSlot _ same
      · exact .inr xy
      · exact .inl yx
    · have h : s ∈ (rules m).filter (·.name == a.release.name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr name⟩
      have singleton : (rules m).filter (·.name == a.release.name) = [a.release] := by cases a <;> rfl
      obtain rfl := List.mem_singleton.mp (singleton ▸ h)
      apply clear_of_separate_fresh (step.firingAt valid) _ rfl
      rw [← hTag]
      intro same
      obtain ⟨b,π,u,registered,_,id,key⟩ := origin valid step a.fact
        (by cases a <;> exact List.getElem_mem (n := 0) (by decide))
        (by cases a <;> decide) (principal := cls (a.principal.inst ρ)) (key := cls (fr ρ a.keyName)) rfl
      have owner := (identify valid registered issued (key.trans same)).2
      apply quiet
      refine ⟨((k+1 : Nat) : Rat),?_⟩
      rw [← owner, id]
      cases a <;> exact (step.firingAt valid).action _ (List.getElem_mem (n := 0) (by decide)))
    use (Nat.le_refl _) p mem
  have sel : cls (fr σ a.keyName) ∈ select (cols a) (p.inst E τ) := by
    change _ ∈ (((cols a).lookup p.name).getD []).filterMap _
    rw [label,show (cols a).lookup "K" = some [0] by cases a <;> decide +kernel]
    exact List.mem_filterMap.mpr ⟨0,List.mem_singleton_self _,field⟩
  have bit := congrFun (safe _ sel) []
  rw [hTag] at bit
  exact Bool.noConfusion (show true = false from (decide_eq_true (rfl : tag = tag)).symm.trans bit)

end Visa_DDA_Low_Fix.SigningRegistration
