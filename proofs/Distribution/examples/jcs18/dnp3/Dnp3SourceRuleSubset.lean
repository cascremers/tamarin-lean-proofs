import TamarinDyLean.Correspondence.ReorderedSignature
import Generated.Correspondence.Distribution.examples.jcs18.dnp3.Dnp3
import Generated.SemanticResults.Distribution.examples.jcs18.trace_existence.Dnp3TraceExistsDYProofs

open Tamarin.Semantics

namespace DNP3Asymm

private theorem contained {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α}
    (check : xs.all (ys.contains ·) = true) : xs ⊆ ys := by
  intro x hx
  simpa using List.all_eq_true.mp check x hx

private theorem sameMembers {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α}
    (forward : xs.all (ys.contains ·) = true) (backward : ys.all (xs.contains ·) = true) :
    ∀ x, x ∈ xs ↔ x ∈ ys := fun _ => ⟨fun h => contained forward h, fun h => contained backward h⟩

private theorem same_language : ReorderedSignature.SameLanguage deep.sig DNP3AsymmTraceExists.deep.sig :=
  ⟨sameMembers (by decide +kernel) (by decide +kernel), rfl,
    sameMembers (by decide +kernel) (by decide +kernel), rfl,
    sameMembers (by decide +kernel) (by decide +kernel)⟩

private theorem protocol_in_trace : deep.rules.Sublist DNP3AsymmTraceExists.deep.rules := by
  restrictions_sublist

private def fields (r : Rule) := (r.name, r.premises, r.actions, r.conclusions)

private theorem eq_of_fields {a b : Rule} (h : fields a = fields b) : a = b := by
  cases a; cases b
  simp_all [fields]

private theorem deduction_in_trace :
    messageDeductionRules deep.sig ⊆ messageDeductionRules DNP3AsymmTraceExists.deep.sig := by
  have check : ((messageDeductionRules deep.sig).map fields).all
      (((messageDeductionRules DNP3AsymmTraceExists.deep.sig).map fields).contains ·) = true := by decide +kernel
  intro r hr
  have mem : fields r ∈ (messageDeductionRules deep.sig).map fields := List.mem_map.mpr ⟨r, hr, rfl⟩
  obtain ⟨s, hs, equal⟩ := List.mem_map.mp (contained check mem)
  exact eq_of_fields equal ▸ hs

theorem of_trace_model {L : Lemma} (proof : Holds FV PV DNP3AsymmTraceExists.deep L)
    (universal : L.traceQuantifier = .allTraces) : Holds FV PV deep L := by
  apply ReorderedSignature.of_rule_subset proof same_language _ (List.Subset.refl _) universal
  intro r hr
  exact List.mem_append.mpr ((List.mem_append.mp hr).imp (fun h => protocol_in_trace.subset h)
    (fun h => deduction_in_trace h))

end DNP3Asymm
