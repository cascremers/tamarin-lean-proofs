import External.Shared.ProSeAKA.SubscriberRecipient

namespace CorpusLarge.Prose.PrivateIdentifiers
open Tamarin.Semantics Derivation SealedExposure ConstructorOccurrence Exposure
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

abbrev TaggedCompromise (m : Variant) (ex : m.Exe) (tag : String) (t : Rat) := ∃ x : M, x.Built m.theory.sig ∧
  ∃ k : M, k.Built m.theory.sig ∧ ∃ u, ex.trace.actionOccursAt (row "Rev" [m.cls x,m.cls (pair (lit tag) k)]) u ∧
    ex.trace.actionOccursAt (row "Honest" [m.cls x]) t

private theorem builtFresh {m : Variant} {ex : m.Exe} {r i σ} (fire : Execution.Fired m.theory ex i r σ) (x : String) :
    (fr σ x).Built m.theory.sig := m.theory.built_term (by cases m <;> intro h <;> contradiction) fire.sorted (.var ⟨x,.fresh⟩) (by cases m <;> rfl)

/-- SUCI protects the registered subscriber's permanent identity under the
public key of its own home network. Only disclosures covered by the source
lemma's honesty and compromise conditions are excluded. -/
theorem subscriberPrivate {m : Variant} {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)
    {σ t u} (record : Record m ex σ)
    (honestSub : ex.trace.actionOccursAt (row "Honest" [m.cls (fr σ "supi")]) t)
    (honestHome : ex.trace.actionOccursAt (row "Honest" [m.cls (fr σ "idHN")]) t)
    (keySafe : ¬ TaggedCompromise m ex "skHN" t) (subSafe : ¬ TaggedCompromise m ex "supi" t)
    (channel : NoChannelLeak m ex) (known : ex.trace.actionOccursAt (row "K" [m.cls (fr σ "supi")]) u) : False := by
  classical
  obtain ⟨j,reg,registered,fields⟩ := record
  obtain ⟨i,owner,setup,home⟩ := subscriberHome valid registered
  let target := m.cls (fr reg "supi")
  let lock := fun k : m.Q => decide (k = m.cls (pk (fr owner "sk_HN")))
  let O := observer m .asymmetric target lock
  have slot : (⟨"Fr",false,[.var ⟨"supi",.fresh⟩]⟩ : Fact TheoryTerm) ∈ register.premises := List.getElem_mem (n := 0) (by decide)
  have used : row "Fr" [target] ∈ (register.inst m.equations reg).premises :=
    List.mem_map_of_mem (f := Fact.inst m.equations reg) slot
  have allocated := (registered.allocated_iff valid (cleanFresh m) used "Subscribe").mpr
    ⟨register.actions[0],List.getElem_mem ..,rfl⟩
  have absent : ¬ TaggedLeak m ex "skHN" (fr owner "idHN") (fr owner "sk_HN") := by
    rintro ⟨v,event⟩
    exact keySafe ⟨_,builtFresh setup "idHN",_,builtFresh setup "sk_HN",v,event,(home.trans fields.home) ▸ honestHome⟩
  rw [← fields.sub] at known
  apply allocatedMarked (m := m) (c := .asymmetric) (lock := lock) (allocationValue valid registered _ slot)
  apply publicColumn valid O (subscriberPolicy m) (by cases m <;> decide +kernel) _ known
  intro i r θ fire p mem
  apply SealedExposure.premise valid O (subscriberPolicy m) (packetLaws m) (subExtra m) _ _ _ fire p mem
  · intro j s τ step member
    have ok := List.all_eq_true.mp (subscriberPolicyChecked m) s member
    change check .asymmetric (subscriberPolicy m) (subExtra m) s = true
    simpa [noSkip valid channel step member] using ok
  · intro j s τ step member a allow
    have identify (r : Rule) (label : s.name = r.name) (one : (allRules m).filter (·.name == r.name) = [r]) : s = r :=
      List.mem_singleton.mp (one ▸ (List.mem_filter.mpr ⟨member,beq_iff_eq.mpr label⟩))
    cases a with
    | «variable» x =>
      simp only [subExtra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at allow
      rcases allow with ((ind | ⟨label,hx⟩) | ⟨label,rfl⟩) | ⟨⟨rfl,label⟩,rfl⟩
      · exact independentClear valid allocated step ind
      · obtain rfl := identify register label (by cases m <;> rfl)
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl | rfl
        all_goals apply freshClear step _ rfl
        · exact step.separateSlots registered valid (cleanFresh m) (.var ⟨"supi",.fresh⟩) (.var ⟨"k",.fresh⟩) 0 rfl (by decide)
        · exact step.separateSlots registered valid (cleanFresh m) (.var ⟨"supi",.fresh⟩) (.var ⟨"sqn_root",.fresh⟩) 0 rfl (by decide)
        · exact step.separateSlots registered valid (cleanFresh m) (.var ⟨"supi",.fresh⟩) (.var ⟨"User_info_remote",.fresh⟩) 0 rfl (by decide)
      · obtain rfl := identify subRelease label (by cases m <;> rfl)
        apply freshClear step _ rfl
        intro same
        have h : m.cls (fr τ "supi") = m.cls (fr σ "supi") := same.trans fields.sub
        exact subSafe ⟨_,builtFresh step "supi",_,builtFresh step "supi",_,
          (step.firingAt valid).action subRelease.actions[0] (List.getElem_mem ..),h ▸ honestSub⟩
      · obtain rfl := identify R[21] label rfl
        have slotId : (⟨"Fr",false,[idTerm]⟩ : Fact TheoryTerm) ∈ R[21].premises := List.getElem_mem (n := 6) (by decide)
        apply allocatedClear (allocationValue valid step idTerm slotId)
        exact step.separateByAction registered valid (cleanFresh _) idTerm (.var ⟨"supi",.fresh⟩) slotId slot "Subscribe" (by decide) (by decide)
    | box f args =>
      simp only [subExtra,Bool.and_eq_true,beq_iff_eq] at allow
      obtain ⟨label,eq⟩ := allow
      obtain rfl := identify (clientStart m) label (by cases m <;> rfl)
      cases eq
      by_cases same : m.cls (fr τ "supi") = target
      · apply sealProtected O
        exact decide_eq_true (recipient valid registered setup home step same)
      · apply sealClear O
        let body : TheoryTerm := .app "pair" [.var ⟨"supi",.fresh⟩,.var ⟨"R",.fresh⟩]
        change O.term (body.inst τ) = clear
        rw [← SealedExposure.sound]
        change branch (O.term (fr τ "supi")) (O.term (fr τ "R")) = clear
        have a : O.term (fr τ "supi") = clear := freshClear step ⟨"supi",.fresh⟩ rfl same
        have b : O.value τ (.variable ⟨"R",.fresh⟩) = clear := independentClear valid allocated step (by cases m <;> decide +kernel)
        change O.term (fr τ "R") = clear at b
        rw [a,b,branch_clear]
  · intro j s τ step k persistent mem
    change decide (MsgE.applySym "pk" [m.cls (k.inst τ)] = m.cls (pk (fr owner "sk_HN"))) = false
    apply decide_eq_false
    intro eq
    rw [← show m.cls (pk (k.inst τ)) = MsgE.applySym "pk" [m.cls (k.inst τ)] from Msg.cls_app ..] at eq
    exact homeKeyPrivate valid setup absent step ⟨"K",persistent,[k]⟩ mem rfl (congrArg some (publicKeyInjective m eq))

end CorpusLarge.Prose.PrivateIdentifiers
