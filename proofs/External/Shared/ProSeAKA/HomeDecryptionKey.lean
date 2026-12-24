import External.Shared.ProSeAKA.ChosenIdentifier

namespace CorpusLarge.Prose.PrivateIdentifiers
open Tamarin.Semantics Derivation Exposure
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

abbrev homeSetup := Variant.cp.theory.rules[5]
abbrev homeRelease := Variant.cp.theory.rules[16]
abbrev subRelease := Variant.cp.theory.rules[11]

def homeColumns (m : Variant) := columns m ([("Fr",0),("HN",1)] ++ match m with
  | .cp => [("St_1_HN",9),("St_2_HN",9)]
  | .up => [("St_1_HN",10)])

private def extra (m : Variant) (r : Rule) (x : Var) := independent "HomeNet" r x ||
  (r.name == homeSetup.name && x == ⟨"idHN",.fresh⟩) ||
  (r.name == homeRelease.name && x == ⟨"sk_HN",.fresh⟩) ||
  (m == .up && r.name == R[21].name && x == ⟨"UP_PRUKID",.msg⟩)

private theorem checked (m : Variant) : (allRules m).all (checkedUsing (homeColumns m) (extra m)) = true := by
  cases m <;> decide +kernel

abbrev TaggedLeak (m : Variant) (ex : m.Exe) (tag : String) (who secret : M) :=
  ∃ t, ex.trace.actionOccursAt (row "Rev" [m.cls who,m.cls (pair (lit tag) secret)]) t

/-- Only disclosure of the selected home network's decryption key can expose
that key. Each other network remains free to disclose its own key. -/
theorem homeKeyPrivate {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)
    {j τ i r σ} (setup : Execution.Fired m.theory ex j homeSetup τ)
    (absent : ¬ TaggedLeak m ex "skHN" (fr τ "idHN") (fr τ "sk_HN"))
    (fire : Execution.Fired m.theory ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) (name : p.name = "K")
    (known : (p.inst m.equations σ).args[0]? = some (m.cls (fr τ "sk_HN"))) : False := by
  classical
  obtain ⟨tag,hTag⟩ := setup.sorted ⟨"sk_HN",.fresh⟩
  change fr τ "sk_HN" = .fresh tag at hTag
  have clean := cleanFresh m
  have used : row "Fr" [m.cls (fr τ "sk_HN")] ∈ (homeSetup.inst m.equations τ).premises :=
    List.mem_map_of_mem (f := Fact.inst m.equations τ) (List.getElem_mem (l := homeSetup.premises) (n := 0) (by decide))
  have allocated := (setup.allocated_iff valid clean used "HomeNet").mpr ⟨homeSetup.actions[0],List.getElem_mem ..,rfl⟩
  rw [hTag] at allocated
  have basis : ∀ e ∈ m.equations, e ∈ Exposure.equations := by cases m <;> decide +kernel
  have ok := respects basis tag
  have safe := safePremiseBefore ok (homeColumns m) (extra m) (checked m) valid (cutoff := i) (by
    intro k s ρ lt step member x allow
    simp only [extra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at allow
    rcases allow with ((ind | ⟨label,rfl⟩) | ⟨label,rfl⟩) | ⟨⟨rfl,label⟩,rfl⟩
    · exact clearIndependentAllocation valid clean allocated step ind
    · have h : s ∈ (allRules m).filter (·.name == homeSetup.name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr label⟩
      have names : (allRules m).filter (·.name == homeSetup.name) = [homeSetup] := by cases m <;> rfl
      obtain rfl := List.mem_singleton.mp (names ▸ h)
      apply clear_of_separate_fresh (step.firingAt valid) _ rfl
      rw [← hTag]
      exact step.separateSlots setup valid clean (.var ⟨"sk_HN",.fresh⟩) (.var ⟨"idHN",.fresh⟩) 0 rfl (by decide)
    · have h : s ∈ (allRules m).filter (·.name == homeRelease.name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr label⟩
      have names : (allRules m).filter (·.name == homeRelease.name) = [homeRelease] := by cases m <;> rfl
      obtain rfl := List.mem_singleton.mp (names ▸ h)
      obtain ⟨ep,he,π,u,_,reg,eq⟩ := step.origin valid homeRelease.premises[0] (List.getElem_mem ..)
      have ids : m.theory.producers "HN" = [(homeSetup,homeSetup.conclusions[0])] := by cases m <;> rfl
      obtain rfl := List.mem_singleton.mp (ids ▸ he)
      have args := congrArg (fun f : GFact FV PV m.equations => f.args) eq
      apply clear_of_separate_fresh (step.firingAt valid) _ rfl
      rw [← hTag]
      intro same
      have key : m.cls (fr π "sk_HN") = m.cls (fr τ "sk_HN") := (Option.some.inj (col args 1)).trans same
      have both := reg.sameAllocation setup valid clean key (List.getElem_mem (n := 0) (by change 0 < 2; decide)) used
      have eqHome := congrArg (fun g : GroundRuleInstance FV PV m.equations => g.actions[0]?.bind fun a => a.args[0]?) both
      have id : m.cls (fr ρ "idHN") = m.cls (fr τ "idHN") := (Option.some.inj (col args 0)).symm.trans (Option.some.inj eqHome)
      have payload : m.cls (pair (lit "skHN") (fr ρ "sk_HN")) = m.cls (pair (lit "skHN") (fr τ "sk_HN")) := pairClassCong rfl same
      apply absent
      refine ⟨((k+1 : Nat) : Rat),?_⟩
      rw [← id,← payload]
      exact (step.firingAt valid).action homeRelease.actions[0] (List.getElem_mem ..)
    · have h : s ∈ (allRules .up).filter (·.name == R[21].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr label⟩
      change s ∈ [R[21]] at h
      obtain rfl := List.mem_singleton.mp h
      have dis := step.separateByAction setup valid clean idTerm (.var ⟨"sk_HN",.fresh⟩)
        (List.getElem_mem (n := 6) (by decide)) (List.getElem_mem (n := 0) (by decide)) "HomeNet" (by decide) (by decide)
      obtain ⟨n,value⟩ := allocationValue valid step idTerm (List.getElem_mem (n := 6) (by decide))
      change (model tag).onClass ok (Variant.up.cls (v ρ "UP_PRUKID")) = _
      rw [show Variant.up.cls (v ρ "UP_PRUKID") = Variant.up.cls (.fresh n) from value]
      have ne : n ≠ tag := fun eq => dis (value.trans ((congrArg (fun n => Variant.up.cls (.fresh n)) eq).trans (congrArg Variant.up.cls hTag).symm))
      funext path
      exact decide_eq_false ne) fire (Nat.le_refl _) p mem
  have chosen : m.cls (fr τ "sk_HN") ∈ select (homeColumns m) (p.inst m.equations σ) := by
    change _ ∈ (((homeColumns m).lookup p.name).getD []).filterMap _
    rw [name]
    have cols : (homeColumns m).lookup "K" = some [0] := by cases m <;> decide +kernel
    rw [cols]
    exact List.mem_filterMap.mpr ⟨0,List.mem_singleton_self _,known⟩
  have bit := congrFun (safe _ chosen) []
  rw [hTag] at bit
  exact Bool.noConfusion (show true = false from (decide_eq_true (rfl : tag = tag)).symm.trans bit)

end CorpusLarge.Prose.PrivateIdentifiers
