import External.matter_case_accurate_clock.case.DHFields

namespace MatterCASE.DHNetwork
open Tamarin.Semantics Ephemeral FabricKeys SigningKeys Signatures EphemeralDH DHFields DHObservation

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem fabric {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[0] σ) (_pre : values ex σ (input rules[0])) : values ex σ (output rules[0]) := by
  have h0 : Public (view ex (cls (σ ⟨"ipk",.fresh⟩))) := by
    apply freshPublic fire ⟨"ipk",.fresh⟩ rfl
    · intro τ j made; exact otherSlot valid fire made (.var ⟨"ipk",.fresh⟩) (.var ⟨"iEphsK",.fresh⟩) (by decide +kernel) (by decide +kernel) "Eph_I" (by decide +kernel) (by decide +kernel)
    · intro τ j made; exact otherSlot valid fire made (.var ⟨"ipk",.fresh⟩) (.var ⟨"rEphsK",.fresh⟩) (by decide +kernel) (by decide +kernel) "Eph_R" (by decide +kernel) (by decide +kernel)
  have h1 : Public (view ex (cls (σ ⟨"fid",.fresh⟩))) := by
    apply freshPublic fire ⟨"fid",.fresh⟩ rfl
    · intro τ j made; exact otherSlot valid fire made (.var ⟨"fid",.fresh⟩) (.var ⟨"iEphsK",.fresh⟩) (by decide +kernel) (by decide +kernel) "Eph_I" (by decide +kernel) (by decide +kernel)
    · intro τ j made; exact otherSlot valid fire made (.var ⟨"fid",.fresh⟩) (.var ⟨"rEphsK",.fresh⟩) (by decide +kernel) (by decide +kernel) "Eph_R" (by decide +kernel) (by decide +kernel)
  intro t ht
  change t ∈ [rules[0].conclusions[0].args[2], rules[0].conclusions[1].args[0], rules[0].conclusions[2].args[0]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact pairPublic (h1) (zeroPublic)

private theorem commission {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[1] σ) (pre : values ex σ (input rules[1])) : values ex σ (output rules[1]) := by
  have h0 : Public (view ex (cls (σ ⟨"NOsK",.fresh⟩))) := by
    apply freshPublic fire ⟨"NOsK",.fresh⟩ rfl
    · intro τ j made; exact otherSlot valid fire made (.var ⟨"NOsK",.fresh⟩) (.var ⟨"iEphsK",.fresh⟩) (by decide +kernel) (by decide +kernel) "Eph_I" (by decide +kernel) (by decide +kernel)
    · intro τ j made; exact otherSlot valid fire made (.var ⟨"NOsK",.fresh⟩) (.var ⟨"rEphsK",.fresh⟩) (by decide +kernel) (by decide +kernel) "Eph_R" (by decide +kernel) (by decide +kernel)
  have h1 : Public (view ex (cls (σ ⟨"nid",.fresh⟩))) := by
    apply freshPublic fire ⟨"nid",.fresh⟩ rfl
    · intro τ j made; exact otherSlot valid fire made (.var ⟨"nid",.fresh⟩) (.var ⟨"iEphsK",.fresh⟩) (by decide +kernel) (by decide +kernel) "Eph_I" (by decide +kernel) (by decide +kernel)
    · intro τ j made; exact otherSlot valid fire made (.var ⟨"nid",.fresh⟩) (.var ⟨"rEphsK",.fresh⟩) (by decide +kernel) (by decide +kernel) "Eph_R" (by decide +kernel) (by decide +kernel)
  have h2 : Public (view ex (cls (σ ⟨"fid",.fresh⟩))) := pre rules[1].premises[0].args[0] (by decide +kernel)
  intro t ht
  change t ∈ [rules[1].conclusions[0].args[2], rules[1].conclusions[0].args[3], rules[1].conclusions[2].args[0]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact h0
  · exact pairPublic (pairPublic (h1) (pairPublic (h2) (zeroPublic))) (zeroPublic)
  · exact pairPublic (pairPublic (h1) (pairPublic (h2) (zeroPublic))) (zeroPublic)

private theorem nodeReveal {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[3] σ) (pre : values ex σ (input rules[3])) : values ex σ (output rules[3]) := by
  have h0 : Public (view ex (cls (σ ⟨"NOsK",.msg⟩))) := pre rules[3].premises[0].args[2] (by decide +kernel)
  intro t ht
  change t ∈ [rules[3].conclusions[0].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact h0

private theorem fabricReveal {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[4] σ) (pre : values ex σ (input rules[4])) : values ex σ (output rules[4]) := by
  have h0 : Public (view ex (cls (σ ⟨"ipk",.msg⟩))) := pre rules[4].premises[0].args[2] (by decide +kernel)
  intro t ht
  change t ∈ [rules[4].conclusions[0].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact h0

private theorem initiatorReveal {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[5] σ) (_pre : values ex σ (input rules[5])) : values ex σ (output rules[5]) := by
  have h0 : Public (view ex (cls (σ ⟨"iEphsK",.fresh⟩))) := revealedI valid fire
  intro t ht
  change t ∈ [rules[5].conclusions[0].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact h0

private theorem responderReveal {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[6] σ) (_pre : values ex σ (input rules[6])) : values ex σ (output rules[6]) := by
  have h0 : Public (view ex (cls (σ ⟨"rEphsK",.fresh⟩))) := revealedR valid fire
  intro t ht
  change t ∈ [rules[6].conclusions[0].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact h0

private theorem sigma1 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[7] σ) (_pre : values ex σ (input rules[7])) : values ex σ (output rules[7]) := by
  have h0 : Public (view ex (cls (σ ⟨"iRand",.fresh⟩))) := by
    apply freshPublic fire ⟨"iRand",.fresh⟩ rfl
    · intro τ j made; exact fire.separateSlots made valid (by decide +kernel) (.var ⟨"iEphsK",.fresh⟩) (.var ⟨"iRand",.fresh⟩) 3 rfl (by decide +kernel)
    · intro τ j made; exact otherSlot valid fire made (.var ⟨"iRand",.fresh⟩) (.var ⟨"rEphsK",.fresh⟩) (by decide +kernel) (by decide +kernel) "Eph_R" (by decide +kernel) (by decide +kernel)
  have h1 : Public (view ex (cls (σ ⟨"iSid",.fresh⟩))) := by
    apply freshPublic fire ⟨"iSid",.fresh⟩ rfl
    · intro τ j made; exact fire.separateSlots made valid (by decide +kernel) (.var ⟨"iEphsK",.fresh⟩) (.var ⟨"iSid",.fresh⟩) 3 rfl (by decide +kernel)
    · intro τ j made; exact otherSlot valid fire made (.var ⟨"iSid",.fresh⟩) (.var ⟨"rEphsK",.fresh⟩) (by decide +kernel) (by decide +kernel) "Eph_R" (by decide +kernel) (by decide +kernel)
  intro t ht
  change t ∈ [rules[7].conclusions[2].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact pairPublic (namePublic) (pairPublic (h0) (pairPublic (h1) (pairPublic (zeroPublic) (pairPublic (publicShare fire "iEphsK") (namePublic)))))

private theorem sigma2 {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[8] σ) (pre : values ex σ (input rules[8])) : values ex σ (output rules[8]) := by
  have h0 : Public (view ex (cls (σ ⟨"rRand",.fresh⟩))) := by
    apply freshPublic fire ⟨"rRand",.fresh⟩ rfl
    · intro τ j made; exact otherSlot valid fire made (.var ⟨"rRand",.fresh⟩) (.var ⟨"iEphsK",.fresh⟩) (by decide +kernel) (by decide +kernel) "Eph_I" (by decide +kernel) (by decide +kernel)
    · intro τ j made; exact fire.separateSlots made valid (by decide +kernel) (.var ⟨"rEphsK",.fresh⟩) (.var ⟨"rRand",.fresh⟩) 3 rfl (by decide +kernel)
  have h1 : Public (view ex (cls (σ ⟨"rSid",.fresh⟩))) := by
    apply freshPublic fire ⟨"rSid",.fresh⟩ rfl
    · intro τ j made; exact otherSlot valid fire made (.var ⟨"rSid",.fresh⟩) (.var ⟨"iEphsK",.fresh⟩) (by decide +kernel) (by decide +kernel) "Eph_I" (by decide +kernel) (by decide +kernel)
    · intro τ j made; exact fire.separateSlots made valid (by decide +kernel) (.var ⟨"rEphsK",.fresh⟩) (.var ⟨"rSid",.fresh⟩) 3 rfl (by decide +kernel)
  have h2 : Public (view ex (cls (σ ⟨"nocR",.msg⟩))) := pre rules[8].premises[1].args[3] (by decide +kernel)
  have h3 : Public (view ex (cls (σ ⟨"resId",.fresh⟩))) := by
    apply freshPublic fire ⟨"resId",.fresh⟩ rfl
    · intro τ j made; exact otherSlot valid fire made (.var ⟨"resId",.fresh⟩) (.var ⟨"iEphsK",.fresh⟩) (by decide +kernel) (by decide +kernel) "Eph_I" (by decide +kernel) (by decide +kernel)
    · intro τ j made; exact fire.separateSlots made valid (by decide +kernel) (.var ⟨"rEphsK",.fresh⟩) (.var ⟨"resId",.fresh⟩) 3 rfl (by decide +kernel)
  intro t ht
  change t ∈ [rules[8].conclusions[2].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact pairPublic (namePublic) (pairPublic (h0) (pairPublic (h1) (pairPublic (publicShare fire "rEphsK") (pairPublic (h2) (pairPublic (zeroPublic) (h3))))))

private theorem sigma3 {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[9] σ) (pre : values ex σ (input rules[9])) : values ex σ (output rules[9]) := by
  have h0 : Public (view ex (cls (σ ⟨"nocI",.msg⟩))) := pre rules[9].premises[2].args[3] (by decide +kernel)
  intro t ht
  change t ∈ [rules[9].conclusions[1].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact pairPublic (namePublic) (pairPublic (h0) (zeroPublic))

private theorem finish {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[10] σ) (_pre : values ex σ (input rules[10])) : values ex σ (output rules[10]) := by
  intro t ht
  change t ∈ [rules[10].conclusions[1].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact pairPublic (namePublic) (pairPublic (namePublic) (pairPublic (namePublic) (namePublic)))

private theorem outbound {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[12] σ) (pre : values ex σ (input rules[12])) : values ex σ (output rules[12]) := by
  have h0 : Public (view ex (cls (σ ⟨"x",.msg⟩))) := pre rules[12].premises[0].args[0] (by decide +kernel)
  intro t ht
  change t ∈ [rules[12].conclusions[0].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact h0

private theorem inbound {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (_fire : Execution.Fired T ex i rules[13] σ) (pre : values ex σ (input rules[13])) : values ex σ (output rules[13]) := by
  have h0 : Public (view ex (cls (σ ⟨"x",.msg⟩))) := pre rules[13].premises[0].args[0] (by decide +kernel)
  intro t ht
  change t ∈ [rules[13].conclusions[0].args[0], rules[13].actions[0].args[0]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact h0
  · exact h0

private theorem freshKnowledge {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[14] σ) (_pre : values ex σ (input rules[14])) : values ex σ (output rules[14]) := by
  have h0 : Public (view ex (cls (σ ⟨"x",.fresh⟩))) := by
    apply freshPublic fire ⟨"x",.fresh⟩ rfl
    · intro τ j made; exact otherSlot valid fire made (.var ⟨"x",.fresh⟩) (.var ⟨"iEphsK",.fresh⟩) (by decide +kernel) (by decide +kernel) "Eph_I" (by decide +kernel) (by decide +kernel)
    · intro τ j made; exact otherSlot valid fire made (.var ⟨"x",.fresh⟩) (.var ⟨"rEphsK",.fresh⟩) (by decide +kernel) (by decide +kernel) "Eph_R" (by decide +kernel) (by decide +kernel)
  intro t ht
  change t ∈ [rules[14].conclusions[0].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact h0

private theorem publicKnowledge {ex : Exe} (_valid : ex.Valid T.sig T.protocolAndDeductionRules) {i σ}
    (fire : Execution.Fired T ex i rules[15] σ) (_pre : values ex σ (input rules[15])) : values ex σ (output rules[15]) := by
  have h0 : Public (view ex (cls (σ ⟨"x",.pub⟩))) := publicVar fire "x"
  intro t ht
  change t ∈ [rules[15].conclusions[0].args[0]] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact h0

private theorem deduction {ex : Exe} (f : Tamarin.Semantics.FunSym) (σ : GSubst FV PV)
    (pre : values ex σ (input (appKRule f))) : values ex σ (output (appKRule f)) := by
  let ts : List TheoryTerm := (List.range f.arity).map (fun i => .var (deductionArgVar i))
  intro t ht
  change t ∈ [.app f.name ts] at ht
  obtain rfl := List.mem_singleton.mp ht
  rw [Term.inst_app]
  change Public (op f.name ((algebra (selected ex)).evalList (ts.map (Term.inst σ))))
  rw [EquationModel.evalList_eq_map]
  apply publicOp
  intro x hx
  obtain ⟨msg,hm,rfl⟩ := List.mem_map.mp hx
  obtain ⟨t,member,rfl⟩ := List.mem_map.mp hm
  apply pre t
  apply List.mem_flatMap.mpr
  refine ⟨⟨"K",true,[t]⟩,List.mem_map_of_mem (f := fun z : TheoryTerm => (⟨"K",true,[z]⟩ : Fact TheoryTerm)) member,?_⟩
  exact List.mem_singleton_self _

private theorem preserves {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (member : r ∈ rules) (pre : ∀ p ∈ r.premises, safe ex (p.inst E σ)) :
    ∀ p ∈ r.conclusions ++ r.actions, safe ex (p.inst E σ) := by
  apply ColumnInvariant.outputHolds
  by_cases empty : output r = []
  · intro t h; change t ∈ output r at h; rw [empty] at h; contradiction
  have active : r ∈ rules.filter (fun r => !(output r).isEmpty) := List.mem_filter.mpr ⟨member,by simpa using empty⟩
  change r ∈ [rules[0],rules[1],rules[3],rules[4],rules[5],rules[6],rules[7],rules[8],rules[9],rules[10],rules[12],rules[13],rules[14],rules[15]] ++ T.sig.funs.map appKRule at active
  rcases List.mem_append.mp active with active | app
  case inr =>
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp app
    exact deduction f σ (ColumnInvariant.inputValues pre)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at active
  rcases active with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fabric valid fire (ColumnInvariant.inputValues pre)
  · exact commission valid fire (ColumnInvariant.inputValues pre)
  · exact nodeReveal valid fire (ColumnInvariant.inputValues pre)
  · exact fabricReveal valid fire (ColumnInvariant.inputValues pre)
  · exact initiatorReveal valid fire (ColumnInvariant.inputValues pre)
  · exact responderReveal valid fire (ColumnInvariant.inputValues pre)
  · exact sigma1 valid fire (ColumnInvariant.inputValues pre)
  · exact sigma2 valid fire (ColumnInvariant.inputValues pre)
  · exact sigma3 valid fire (ColumnInvariant.inputValues pre)
  · exact finish valid fire (ColumnInvariant.inputValues pre)
  · exact outbound valid fire (ColumnInvariant.inputValues pre)
  · exact inbound valid fire (ColumnInvariant.inputValues pre)
  · exact freshKnowledge valid fire (ColumnInvariant.inputValues pre)
  · exact publicKnowledge valid fire (ColumnInvariant.inputValues pre)

theorem premise {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) :
    safe ex (p.inst E σ) := fire.premise_invariant valid (safe ex) (preserves valid) p mem

theorem network {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) {x : Q} {t}
    (seen : ex.trace.actionOccursAt (row "K" [x]) t) : Public (view ex x) :=
  Execution.valid_action_invariant valid (safe ex) (preserves valid) seen x (List.mem_singleton_self _)

end MatterCASE.DHNetwork
