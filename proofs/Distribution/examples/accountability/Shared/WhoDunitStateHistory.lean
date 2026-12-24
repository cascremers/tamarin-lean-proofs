import Distribution.examples.accountability.Shared.WhoDunitSessionEvidence

namespace WhoDunit.Blame
open Tamarin.Semantics
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

noncomputable abbrev arg (f : GFact FV PV E) (i : Nat) := view (f.args.getD i (Q (.pub "0".toUTF8)))

private def stateNames : List String := [
  "Let_111111121111211",
  "Let_11111112111211",
  "Let_111111121112111",
  "Semistate_1111111211111111",
  "State_1111111",
  "State_11111112",
  "State_111111121",
  "State_1111111211",
  "State_11111112111",
  "State_111111121111",
  "State_111111121111111",
  "State_1111111211111111",
  "State_1111111211112",
  "State_11111112111121",
  "State_111111121111211",
  "State_1111111211112111",
  "State_111111121112",
  "State_1111111211121",
  "State_11111112111211",
  "State_111111121112111",
  "State_1111111211121111",
  "State_11111112111211111",
  "State_111111121112111111",
  "State_1111111211121111112",
  "State_11111112111211111121",
  "State_111111121121111",
  "State_1111111211211111",
  "State_1111111211211112",
  "State_11111112112111121"]

/-- The selected identities and the sender's single input follow their linear session states.
The judge additionally retains both successful signature checks and its comparison. -/
noncomputable def evidence (ex : Exe) (f : GFact FV PV E) : Prop :=
  f.name ∈ stateNames → match f.name with
  | "State_1111111" => (Selected ex (arg f 5) (arg f 0) (arg f 1))
  | "State_11111112" | "State_111111121" | "State_1111111211" | "State_11111112111" | "State_111111121111" | "State_111111121112" | "State_1111111211112" | "State_11111112111121" | "State_111111121111211" | "State_1111111211112111" | "State_1111111211121" | "State_11111112111211" | "State_111111121112111" => (Session ex (arg f 5) (arg f 0) (arg f 1))
  | "State_111111121111111" | "State_1111111211111111" | "Semistate_1111111211111111" => (Choice ex (arg f 5) (arg f 6))
  | "Let_111111121111211" | "Let_11111112111211" | "Let_111111121112111" => (Session ex (arg f 6) (arg f 1) (arg f 2))
  | "State_1111111211121111" => (Session ex (arg f 5) (arg f 0) (arg f 1)) ∧ (signedBy (arg f 7) (arg f 5) (arg f 11) (arg f 0))
  | "State_11111112111211111" | "State_111111121112111111" => (Session ex (arg f 5) (arg f 0) (arg f 1)) ∧ (signedBy (arg f 7) (arg f 5) (arg f 11) (arg f 0)) ∧ (signedBy (arg f 8) (arg f 5) (arg f 10) (arg f 0))
  | "State_1111111211121111112" | "State_11111112111211111121" => (Session ex (arg f 5) (arg f 0) (arg f 1)) ∧ (signedBy (arg f 7) (arg f 5) (arg f 11) (arg f 0)) ∧ (signedBy (arg f 8) (arg f 5) (arg f 10) (arg f 0)) ∧ ((arg f 11) ≠ (arg f 10))
  | "State_111111121121111" | "State_1111111211211111" | "State_1111111211211112" | "State_11111112112111121" => (Corrupted ex (arg f 0))
  | _ => True

private theorem preserve (ctx : Context) {i r σ} (f : Fired ctx.ex i r σ) (hr : r ∈ R ++ [freshRule])
    (pre : ∀ p ∈ r.premises, evidence ctx.ex (p.inst E σ)) (p : Tamarin.Semantics.Fact TheoryTerm)
    (hp : p ∈ r.conclusions ++ r.actions) : evidence ctx.ex (p.inst E σ) := by
  intro named
  have found : (r,p) ∈ deep.namedOutputs stateNames := List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr
    ⟨p,List.mem_filter.mpr ⟨hp,List.contains_iff_mem.mpr named⟩,rfl⟩⟩
  change (r,p) ∈ [(R[8],R[8].conclusions[0]),
    (R[10],R[10].conclusions[0]),
    (R[12],R[12].conclusions[0]),
    (R[13],R[13].conclusions[0]),
    (R[14],R[14].conclusions[0]),
    (R[15],R[15].conclusions[0]),
    (R[15],R[15].conclusions[1]),
    (R[16],R[16].conclusions[1]),
    (R[18],R[18].conclusions[0]),
    (R[19],R[19].conclusions[1]),
    (R[20],R[20].conclusions[1]),
    (R[21],R[21].conclusions[0]),
    (R[26],R[26].conclusions[0]),
    (R[27],R[27].conclusions[0]),
    (R[28],R[28].conclusions[0]),
    (R[29],R[29].conclusions[0]),
    (R[30],R[30].conclusions[0]),
    (R[31],R[31].conclusions[0]),
    (R[38],R[38].conclusions[0]),
    (R[39],R[39].conclusions[0]),
    (R[40],R[40].conclusions[0]),
    (R[41],R[41].conclusions[0]),
    (R[42],R[42].conclusions[0]),
    (R[43],R[43].conclusions[0]),
    (R[44],R[44].conclusions[0]),
    (R[45],R[45].conclusions[0]),
    (R[46],R[46].conclusions[0]),
    (R[47],R[47].conclusions[0]),
    (R[49],R[49].conclusions[0]),
    (R[51],R[51].conclusions[0]),
    (R[54],R[54].conclusions[0]),
    (R[57],R[57].conclusions[0]),
    (R[70],R[70].conclusions[0]),
    (R[71],R[71].conclusions[0]),
    (R[72],R[72].conclusions[0]),
    (R[77],R[77].conclusions[0])] at found
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  · exact ⟨i,σ,f,rfl,rfl,rfl⟩
  · have old := pre R[10].premises[0] (.head _) (by change "State_1111111" ∈ stateNames; decide +kernel)
    exact ⟨old,distinct ctx f R[10].actions[0].args[0] R[10].actions[0].args[1] R[10].actions[0] (.head _) (by decide +kernel) (by decide +kernel) rfl⟩
  · have old := pre R[12].premises[0] (.head _) (by change "State_11111112" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[13].premises[0] (.head _) (by change "State_111111121" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[14].premises[0] (.head _) (by change "State_1111111211" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[15].premises[0] (.head _) (by change "State_11111112111" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[15].premises[0] (.head _) (by change "State_11111112111" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[16].premises[0] (.head _) (by change "State_111111121111" ∈ stateNames; decide +kernel)
    exact old
  · exact ⟨i,σ,f,rfl,rfl⟩
  · have old := pre R[19].premises[0] (.head _) (by change "State_111111121111111" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[20].premises[0] (.head _) (by change "State_111111121111111" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[21].premises[0] (.head _) (by change "Semistate_1111111211111111" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[26].premises[0] (.head _) (by change "State_1111111211112" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[27].premises[0] (.head _) (by change "State_11111112111121" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[28].premises[0] (.head _) (by change "Let_111111121111211" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[29].premises[0] (.head _) (by change "State_11111112111121" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[30].premises[0] (.head _) (by change "Let_111111121111211" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[31].premises[0] (.head _) (by change "State_111111121111211" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[38].premises[0] (.head _) (by change "State_111111121112" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[39].premises[0] (.head _) (by change "State_1111111211121" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[40].premises[0] (.head _) (by change "Let_11111112111211" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[41].premises[0] (.head _) (by change "State_1111111211121" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[42].premises[0] (.head _) (by change "Let_11111112111211" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[43].premises[0] (.head _) (by change "State_11111112111211" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[44].premises[0] (.head _) (by change "Let_111111121112111" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[45].premises[0] (.head _) (by change "State_11111112111211" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[46].premises[0] (.head _) (by change "Let_111111121112111" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[47].premises[0] (.head _) (by change "State_111111121112111" ∈ stateNames; decide +kernel)
    exact ⟨old, verifiedSenderReport ctx f⟩
  · have old := pre R[49].premises[0] (.head _) (by change "State_1111111211121111" ∈ stateNames; decide +kernel)
    exact ⟨old.1, old.2, verifiedAuditedReport ctx f⟩
  · have old := pre R[51].premises[0] (.head _) (by change "State_11111112111211111" ∈ stateNames; decide +kernel)
    exact ⟨old.1, old.2.1, old.2.2⟩
  · have old := pre R[54].premises[0] (.head _) (by change "State_111111121112111111" ∈ stateNames; decide +kernel)
    exact ⟨old.1, old.2.1, old.2.2, distinct ctx f R[54].actions[0].args[0] R[54].actions[0].args[1] R[54].actions[0] (.head _) (by decide +kernel) (by decide +kernel) rfl⟩
  · have old := pre R[57].premises[0] (.head _) (by change "State_1111111211121111112" ∈ stateNames; decide +kernel)
    exact ⟨old.1, old.2.1, old.2.2.1, old.2.2.2⟩
  · have seen := (f.firingAt ctx.valid).action R[70].actions[0] (.head _)
    have corr : Corrupted ctx.ex (P σ "p.1") := by
      refine ⟨tick i,?_⟩
      change ctx.ex.trace.actionOccursAt ⟨"Corrupted",false,[Q (message (P σ "p.1"))]⟩ (tick i)
      rw [messageClass]; exact seen
    exact corr
  · have old := pre R[71].premises[0] (.head _) (by change "State_111111121121111" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[72].premises[0] (.head _) (by change "State_111111121121111" ∈ stateNames; decide +kernel)
    exact old
  · have old := pre R[77].premises[0] (.head _) (by change "State_1111111211211112" ∈ stateNames; decide +kernel)
    exact old

theorem fromPremise (ctx : Context) {i r σ} (f : Fired ctx.ex i r σ) (p : Tamarin.Semantics.Fact TheoryTerm)
    (hp : p ∈ r.premises) : evidence ctx.ex (p.inst E σ) :=
  f.premise_invariant ctx.valid _ (preserve ctx) p hp

end WhoDunit.Blame
