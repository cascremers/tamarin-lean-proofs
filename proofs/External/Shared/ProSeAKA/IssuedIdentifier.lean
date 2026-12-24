import External.Shared.ProSeAKA.ChosenIdentifier

namespace CorpusLarge.Prose.PrivateIdentifiers
open Tamarin.Semantics Derivation SealedExposure ConstructorOccurrence Exposure
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
private abbrev m := Variant.up
private abbrev cls := m.cls

/-- An identifier issued by an uncompromised home network stays private. The
GPI encryption key can be identified through its subscriber-derived CK. -/
theorem issuedPrivate {ex : m.Exe} (valid : ex.Valid m.theory.sig m.theory.protocolAndDeductionRules)
    {j owner} (issued : Execution.Fired m.theory ex j R[21] owner)
    (quiet : Uncompromised m ex owner) (channel : NoChannelLeak m ex) {t}
    (seen : ex.trace.actionOccursAt (row "K" [cls (v owner "UP_PRUKID")]) t) : False := by
  classical
  let D : Context m ex := ⟨valid,owner,homeRecord (m := m) valid issued,quiet⟩
  let lock := fun x => bit D.seed x
  let target := cls (v owner "UP_PRUKID")
  let O := observer m .symmetric target lock
  have slot : (⟨"Fr",false,[idTerm]⟩ : Fact TheoryTerm) ∈ R[21].premises := List.getElem_mem (n := 6) (by decide)
  have used : row "Fr" [target] ∈ (R[21].inst m.equations owner).premises :=
    List.mem_map_of_mem (f := Fact.inst m.equations owner) slot
  have allocation := (issued.allocated_iff valid (cleanFresh m) used "Start_HN_Session").mpr
    ⟨R[21].actions[2],List.getElem_mem ..,rfl⟩
  apply allocatedMarked (m := m) (c := .symmetric) (lock := lock) (allocationValue valid issued idTerm slot)
  apply publicColumn valid O idPolicy (by decide +kernel) _ seen
  intro i r σ fire p mem
  apply SealedExposure.premise valid O idPolicy (packetLaws m) idExtra _ _ _ fire p mem
  · intro j s τ step member
    have ok := List.all_eq_true.mp idPolicyChecked s member
    change check .symmetric idPolicy idExtra s = true
    simpa [noSkip valid channel step member] using ok
  · intro j s τ step member a allow
    have home (label : s.name = R[21].name) : s = R[21] := by
      have h : s ∈ (allRules m).filter (·.name == R[21].name) := List.mem_filter.mpr ⟨member,beq_iff_eq.mpr label⟩
      change s ∈ [R[21]] at h
      exact List.mem_singleton.mp h
    cases a with
    | «variable» x =>
      simp only [idExtra,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at allow
      rcases allow with ind | ⟨label,hx⟩
      · exact independentClear valid allocation step ind
      · obtain rfl := home label
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl
        all_goals
          apply freshClear step _ rfl
        · exact step.separateSlots issued valid (cleanFresh m) idTerm (.var ⟨"RAND",.fresh⟩) 6 rfl (by decide +kernel)
        · exact step.separateSlots issued valid (cleanFresh m) idTerm (.var ⟨"Nonce2",.fresh⟩) 6 rfl (by decide +kernel)
    | box f args =>
      simp only [idExtra,Bool.and_eq_true,beq_iff_eq] at allow
      obtain ⟨label,eq⟩ := allow
      obtain rfl := home label
      cases eq
      by_cases same : cls (v τ "UP_PRUKID") = target
      · have both := step.sameAllocation issued valid (cleanFresh m) same
          (List.getElem_mem (n := 6) (by change 6 < 9; decide)) used
        have field := congrArg (fun ri : GroundRuleInstance FV PV m.equations => ri.premises[2]?.bind fun f => f.args[2]?) both
        have key : cls (fr τ "k") = cls (fr owner "k") := Option.some.inj field
        apply sealProtected O
        let n := fr τ "RAND"
        let info := pair n (pair (fr τ "supi") (lit "GPI_confidentiality"))
        have eq : cls (gpiKeyTerm.inst τ) = cls (deriveKey (cipherPair (fr owner "k") n) info) :=
          binaryCong m "KDF" (pairClassCong (binaryCong m "f3" key (Eq.refl (cls n)))
            (binaryCong m "f4" key (Eq.refl (cls n)))) (Eq.refl (cls info))
        change bit D.seed (cls (gpiKeyTerm.inst τ)) = true
        rw [eq]
        exact D.seedMarked n info
      · exact sealClear O _ _ (allocatedClear (allocationValue valid step idTerm slot) same)
  · intro j s τ step k persistent mem
    have pre := D.seed.protectedPremises step ⟨"K",persistent,[k]⟩ mem
    exact congrFun (pre (cls (k.inst τ)) (by change _ ∈ [cls (k.inst τ)]; exact List.mem_singleton_self _)) []

end CorpusLarge.Prose.PrivateIdentifiers
