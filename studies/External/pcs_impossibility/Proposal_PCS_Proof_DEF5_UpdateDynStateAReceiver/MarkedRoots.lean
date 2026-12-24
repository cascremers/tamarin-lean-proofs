import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.ConversationKeys

namespace Proposal.MarkedRoots
open Tamarin.Semantics GroundExecution ConversationKeys
set_option maxHeartbeats 2000000
abbrev rules := T.protocolAndDeductionRules ++ [freshRule]
def layout : String → Option (Nat × Nat)
  | "DynamicStateA" | "DynamicStateB" => some (1,5)
  | "CompromisedDynamicStateA" | "CompromisedDynamicStateB" => some (2,6)
  | "UpdateDynamicStateA" | "UpdateDynamicStateB" => some (1,6)
  | _ => none
abbrev atArg (f : GFact FV PV E) (i : Nat) := f.args[i]?.getD (cls (.fresh 0))

def At {ex} (a : Marker ex) (i : Nat) (ids : List Q) (key : Q) :=
  a.has key → a.index ≤ i ∧ ids = parties a.env

def Tracked {ex} (a : Marker ex) (i : Nat) (f : GFact FV PV E) := match layout f.name with
  | none => True
  | some (offset,k) => At a i (fromArgs f.args offset) (atArg f k)

private theorem inheritAt {ex} {a : Marker ex} {i j ids key} (lt : j < i) (h : At a j ids key) : At a i ids key :=
  fun hit => ⟨Nat.le_trans (h hit).1 (Nat.le_of_lt lt),(h hit).2⟩

private theorem newRoot {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (a : Marker ex) {i r σ}
    (fire : Execution.Fired T ex i r σ) (member : r ∈ rules) (v : String)
    (diff : ∀ b : Birth, Execution.otherByActions b.rule ⟨b.secret,.fresh⟩ r ⟨v,.fresh⟩ = true ∨
      (r = b.rule ∧ v = b.secret)) (hit : a.atom (cls (fr σ v))) : a.index ≤ i ∧ parties σ = parties a.env := by
  rcases diff a.kind with d | ⟨rfl,rfl⟩
  · exact (a.other valid fire member v d hit).elim
  · have eq := a.same valid fire hit
    exact ⟨Nat.le_of_eq eq.1,eq.2⟩

private theorem start {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (a : Marker ex) {i r σ}
    (fire : Execution.Fired T ex i r σ) (member : r ∈ rules)
    (rk : ∀ b : Birth, Execution.otherByActions b.rule ⟨b.secret,.fresh⟩ r ⟨"rk",.fresh⟩ = true ∨ (r = b.rule ∧ "rk" = b.secret))
    (other : ∀ b : Birth, Execution.otherByActions b.rule ⟨b.secret,.fresh⟩ r ⟨"next_rk",.fresh⟩ = true) :
    At a i (parties σ) (cls (initial σ)) := by
  intro hit
  rcases (a.pair ..).mp hit with h | h
  · exact newRoot valid a fire member "rk" rk ((a.fresh fire _).mp h)
  · exact (a.other valid fire member _ (other _) h).elim

private theorem send {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (a : Marker ex) {i r σ}
    (fire : Execution.Fired T ex i r σ) (member : r ∈ rules) (prev : At a i (parties σ) (cls (old σ)))
    (diff : ∀ b : Birth, Execution.otherByActions b.rule ⟨b.secret,.fresh⟩ r ⟨"new_rootkey",.fresh⟩ = true ∨
      (r = b.rule ∧ "new_rootkey" = b.secret)) : At a i (parties σ) (cls (next σ)) := by
  intro hit
  rcases (a.pair ..).mp hit with h | h
  · exact prev h
  · exact newRoot valid a fire member _ diff h

private def writers := rules.flatMap fun r => (r.conclusions.filter (fun f => (layout f.name).isSome)).map (r, ·)

private theorem transition {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (a : Marker ex) {i r σ}
    (fire : Execution.Fired T ex i r σ) (member : r ∈ rules)
    (pre : ∀ p ∈ r.premises, ∃ j < i, Tracked a j (p.inst E σ)) (c : Fact TheoryTerm) (mem : c ∈ r.conclusions) :
    Tracked a i (c.inst E σ) := by
  by_cases marked : (layout c.name).isSome = true
  · have writer : (r,c) ∈ writers := List.mem_flatMap.mpr ⟨r,member,List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨mem,marked⟩,rfl⟩⟩
    change (r,c) ∈ [(R[2],R[2].conclusions[0]),(R[2],R[2].conclusions[1]),(R[3],R[3].conclusions[0]),(R[3],R[3].conclusions[1]),(R[4],R[4].conclusions[0]),(R[5],R[5].conclusions[0]),(R[5],R[5].conclusions[1]),(R[6],R[6].conclusions[0]),(R[8],R[8].conclusions[0]),(R[8],R[8].conclusions[1]),(R[9],R[9].conclusions[0]),(R[9],R[9].conclusions[1]),(R[10],R[10].conclusions[0]),(R[10],R[10].conclusions[1]),(R[11],R[11].conclusions[0]),(R[11],R[11].conclusions[1]),(R[12],R[12].conclusions[0]),(R[12],R[12].conclusions[1]),(R[13],R[13].conclusions[0]),(R[14],R[14].conclusions[0]),(R[14],R[14].conclusions[1]),(R[15],R[15].conclusions[0]),(R[20],R[20].conclusions[0]),(R[21],R[21].conclusions[0])] at writer
    simp only [List.mem_cons,List.not_mem_nil,or_false] at writer
    rcases writer with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    · exact start valid a fire member (by intro b; cases b <;> first | exact Or.inl rfl | exact Or.inr ⟨rfl,rfl⟩)
        (by intro b; cases b <;> rfl)
    · exact start valid a fire member (by intro b; cases b <;> first | exact Or.inl rfl | exact Or.inr ⟨rfl,rfl⟩)
        (by intro b; cases b <;> rfl)
    · obtain ⟨j,lt,h⟩ := pre R[3].premises[0] (List.getElem_mem ..)
      exact send valid a fire member (inheritAt lt h) (by intro b; cases b <;> first | exact Or.inl rfl | exact Or.inr ⟨rfl,rfl⟩)
    · obtain ⟨j,lt,h⟩ := pre R[3].premises[0] (List.getElem_mem ..)
      exact send valid a fire member (inheritAt lt h) (by intro b; cases b <;> first | exact Or.inl rfl | exact Or.inr ⟨rfl,rfl⟩)
    · obtain ⟨j,lt,h⟩ := pre R[4].premises[1] (List.getElem_mem ..)
      exact inheritAt lt h
    · obtain ⟨j,lt,h⟩ := pre R[5].premises[0] (List.getElem_mem ..)
      exact send valid a fire member (inheritAt lt h) (by intro b; cases b <;> first | exact Or.inl rfl | exact Or.inr ⟨rfl,rfl⟩)
    · obtain ⟨j,lt,h⟩ := pre R[5].premises[0] (List.getElem_mem ..)
      exact send valid a fire member (inheritAt lt h) (by intro b; cases b <;> first | exact Or.inl rfl | exact Or.inr ⟨rfl,rfl⟩)
    · obtain ⟨j,lt,h⟩ := pre R[6].premises[1] (List.getElem_mem ..)
      exact inheritAt lt h
    · exact start valid a fire member (by intro b; cases b <;> first | exact Or.inl rfl | exact Or.inr ⟨rfl,rfl⟩)
        (by intro b; cases b <;> rfl)
    · exact start valid a fire member (by intro b; cases b <;> first | exact Or.inl rfl | exact Or.inr ⟨rfl,rfl⟩)
        (by intro b; cases b <;> rfl)
    · exact start valid a fire member (by intro b; cases b <;> first | exact Or.inl rfl | exact Or.inr ⟨rfl,rfl⟩)
        (by intro b; cases b <;> rfl)
    · exact start valid a fire member (by intro b; cases b <;> first | exact Or.inl rfl | exact Or.inr ⟨rfl,rfl⟩)
        (by intro b; cases b <;> rfl)
    · obtain ⟨j,lt,h⟩ := pre R[10].premises[0] (List.getElem_mem ..)
      exact inheritAt lt h
    · obtain ⟨j,lt,h⟩ := pre R[10].premises[0] (List.getElem_mem ..)
      exact inheritAt lt h
    · obtain ⟨j,lt,h⟩ := pre R[11].premises[0] (List.getElem_mem ..)
      exact inheritAt lt h
    · obtain ⟨j,lt,h⟩ := pre R[11].premises[0] (List.getElem_mem ..)
      exact inheritAt lt h
    · obtain ⟨j,lt,h⟩ := pre R[12].premises[0] (List.getElem_mem ..)
      exact send valid a fire member (inheritAt lt h) (by intro b; cases b <;> first | exact Or.inl rfl | exact Or.inr ⟨rfl,rfl⟩)
    · obtain ⟨j,lt,h⟩ := pre R[12].premises[0] (List.getElem_mem ..)
      exact send valid a fire member (inheritAt lt h) (by intro b; cases b <;> first | exact Or.inl rfl | exact Or.inr ⟨rfl,rfl⟩)
    · obtain ⟨j,lt,h⟩ := pre R[13].premises[1] (List.getElem_mem ..)
      exact inheritAt lt h
    · obtain ⟨j,lt,h⟩ := pre R[14].premises[0] (List.getElem_mem ..)
      exact send valid a fire member (inheritAt lt h) (by intro b; cases b <;> first | exact Or.inl rfl | exact Or.inr ⟨rfl,rfl⟩)
    · obtain ⟨j,lt,h⟩ := pre R[14].premises[0] (List.getElem_mem ..)
      exact send valid a fire member (inheritAt lt h) (by intro b; cases b <;> first | exact Or.inl rfl | exact Or.inr ⟨rfl,rfl⟩)
    · obtain ⟨j,lt,h⟩ := pre R[15].premises[1] (List.getElem_mem ..)
      exact inheritAt lt h
    · obtain ⟨j,lt,h⟩ := pre R[20].premises[1] (List.getElem_mem ..)
      exact inheritAt lt h
    · obtain ⟨j,lt,h⟩ := pre R[21].premises[1] (List.getElem_mem ..)
      exact inheritAt lt h
  · have h : layout c.name = none := by cases e : layout c.name <;> simp_all
    unfold Tracked
    change (match layout c.name with | none => True | some (off,k) => At a i (fromArgs _ off) (atArg _ k))
    rw [h]; trivial

theorem premise {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (a : Marker ex) {i r σ}
    (fire : Execution.Fired T ex i r σ) (p : Fact TheoryTerm) (mem : p ∈ r.premises) :
    ∃ j < i, Tracked a j (p.inst E σ) := fire.premiseOriginInvariant valid (Tracked a) (transition valid a) p mem

theorem conclusion {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (a : Marker ex) {i r σ}
    (fire : Execution.Fired T ex i r σ) (member : r ∈ rules) (c : Fact TheoryTerm) (mem : c ∈ r.conclusions) :
    Tracked a i (c.inst E σ) := transition valid a fire member (premise valid a fire) c mem

end Proposal.MarkedRoots
