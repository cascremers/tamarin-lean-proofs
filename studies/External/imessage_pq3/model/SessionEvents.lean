import External.imessage_pq3.model.SessionIndex
import TamarinDyLean.ProtocolProofs.StateProvenance
import TamarinDyLean.ProtocolProofs.Coaction
import TamarinDyLean.ProtocolProofs.FreeConstructors

namespace iMessagePQ3.SessionEvents
open Tamarin.Semantics CausalPredecessor SessionIndex
abbrev T := sourceTheory
abbrev R := T.rules
abbrev Q := MsgE FV PV E
abbrev row (s : String) (xs : List Q) : GFact FV PV E := ⟨s,false,xs⟩
abbrev atIndex (xs : List Q) (i : Nat) := xs[i]?.getD (cls one)
abbrev noneKey := cls (.app "None" [])
abbrev justKey (x : Msg FV PV) := cls (.app "Just" [x])
variable {tr : Trace FV PV E}

theorem none_ne_just (x : Msg FV PV) : noneKey ≠ justKey x := by
  intro eq
  let ok : TamarinDyLean.SigOK T.sig :=
    .of_fragment Replay.bytes_disjoint Replay.confluent (TamarinDyLean.parts_of_report Replay.fragment).1
  have roots := (TamarinDyLean.free_application_fields ok (f := "None") (g := "Just")
    (xs := []) (ys := [x]) (by decide) (by decide) (by decide)
    (by decide : T.sig.hasSym "Just" 1 = true) eq).1
  exact (by decide : ("None" : String) ≠ "Just") roots

def ByTime (tr : Trace FV PV E) (t : Rat) (name : String) (xs : List Q) :=
  ∃ u, tr.actionOccursAt (row name xs) u ∧ u ≤ t

theorem ByTime.earlier {t u name xs} (h : ByTime tr u name xs) (lt : u < t) :
    ByTime tr t name xs := by
  obtain ⟨v,a,b⟩ := h
  exact ⟨v,a,Std.le_trans b (Std.le_of_lt lt)⟩

theorem ByTime.strict {t name xs} (h : ByTime tr t name xs) (now : ¬ tr.actionOccursAt (row name xs) t) :
    ∃ u, tr.actionOccursAt (row name xs) u ∧ u < t := by
  obtain ⟨u,a,le⟩ := h
  by_cases eq : u = t
  · exact (now (eq ▸ a)).elim
  · exact ⟨u,a,by grind only⟩

/-- SessionInfo and KeysUsed read fields of the same firing. Preserve both
argument lists before following any local session state. -/
def endpoints : List (Rule × Fact TheoryTerm × Fact TheoryTerm) :=
  [(R[12],R[12].actions[1],R[12].actions[9]),
   (R[13],R[13].actions[1],R[13].actions[5]),
   (R[14],R[14].actions[7],R[14].actions[16]),
   (R[15],R[15].actions[5],R[15].actions[9]),
   (R[18],R[18].actions[1],R[18].actions[7]),
   (R[19],R[19].actions[1],R[19].actions[7]),
   (R[20],R[20].actions[5],R[20].actions[12]),
   (R[21],R[21].actions[6],R[21].actions[13])]

theorem together (valid : IsTrace T.sig T.protocolAndDeductionRules tr) {t ss keys}
    (session : tr.actionOccursAt (row "SessionInfo" ss) t)
    (used : tr.actionOccursAt (row "KeysUsed" keys) t) :
    ∃ ep ∈ endpoints, ∃ σ, FiringAt T tr t ep.1 σ ∧
      (ep.2.1.inst E σ).args = ss ∧ (ep.2.2.inst E σ).args = keys := by
  obtain ⟨ep,he,σ,fire,sessionEq⟩ := T.firing_of_action valid session
  change ep ∈ [(R[12],R[12].actions[1]), (R[13],R[13].actions[1]), (R[14],R[14].actions[7]), (R[15],R[15].actions[5]), (R[18],R[18].actions[1]), (R[19],R[19].actions[1]), (R[20],R[20].actions[5]), (R[21],R[21].actions[6])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have eq := fire.identify_action "KeysUsed" rfl R[12].actions[9] (by rfl) used
    exact ⟨(R[12],R[12].actions[1],R[12].actions[9]),by simp [endpoints],σ,fire,
      congrArg Fact.args sessionEq,congrArg Fact.args eq⟩
  · have eq := fire.identify_action "KeysUsed" rfl R[13].actions[5] (by rfl) used
    exact ⟨(R[13],R[13].actions[1],R[13].actions[5]),by simp [endpoints],σ,fire,
      congrArg Fact.args sessionEq,congrArg Fact.args eq⟩
  · have eq := fire.identify_action "KeysUsed" rfl R[14].actions[16] (by rfl) used
    exact ⟨(R[14],R[14].actions[7],R[14].actions[16]),by simp [endpoints],σ,fire,
      congrArg Fact.args sessionEq,congrArg Fact.args eq⟩
  · have eq := fire.identify_action "KeysUsed" rfl R[15].actions[9] (by rfl) used
    exact ⟨(R[15],R[15].actions[5],R[15].actions[9]),by simp [endpoints],σ,fire,
      congrArg Fact.args sessionEq,congrArg Fact.args eq⟩
  · have eq := fire.identify_action "KeysUsed" rfl R[18].actions[7] (by rfl) used
    exact ⟨(R[18],R[18].actions[1],R[18].actions[7]),by simp [endpoints],σ,fire,
      congrArg Fact.args sessionEq,congrArg Fact.args eq⟩
  · have eq := fire.identify_action "KeysUsed" rfl R[19].actions[7] (by rfl) used
    exact ⟨(R[19],R[19].actions[1],R[19].actions[7]),by simp [endpoints],σ,fire,
      congrArg Fact.args sessionEq,congrArg Fact.args eq⟩
  · have eq := fire.identify_action "KeysUsed" rfl R[20].actions[12] (by rfl) used
    exact ⟨(R[20],R[20].actions[5],R[20].actions[12]),by simp [endpoints],σ,fire,
      congrArg Fact.args sessionEq,congrArg Fact.args eq⟩
  · have eq := fire.identify_action "KeysUsed" rfl R[21].actions[13] (by rfl) used
    exact ⟨(R[21],R[21].actions[6],R[21].actions[13]),by simp [endpoints],σ,fire,
      congrArg Fact.args sessionEq,congrArg Fact.args eq⟩

end iMessagePQ3.SessionEvents
