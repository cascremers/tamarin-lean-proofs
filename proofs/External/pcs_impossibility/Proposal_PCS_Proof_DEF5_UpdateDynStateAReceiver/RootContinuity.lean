import External.pcs_impossibility.Proposal_PCS_Proof_DEF5_UpdateDynStateAReceiver.SessionOrder
import TamarinDyLean.ProtocolProofs.LinearInterval

namespace Proposal.RootContinuity
open Tamarin.Semantics GroundExecution CausalPredecessor ConversationKeys ConversationSessions MarkedRoots
set_option maxHeartbeats 2400000
abbrev states (s : Side) : IndexedBudget.Fields := [(s.state,0)]
inductive Moment where | creation | sending
def Moment.name (m : Moment) (s : Side) : String := match m with | .creation => "HonestCreateDynamicState" | .sending => s.sender
def Moment.slot : Moment → Nat | .creation => 5 | .sending => 6
abbrev events (s : Side) (m : Moment) : IndexedBudget.Fields := [(m.name s,0)]
private def coherent (s : Side) (m : Moment) (r : Rule) :=
  (r.actions.filter (·.name == m.name s)).all fun a =>
    (r.conclusions.filter (·.name == s.state)).all fun c => a.args[m.slot]? == c.args[5]?

private theorem base {ex : Exe} (a : Marker ex) (s : Side) (m : Moment) {i f} (seen : ex.trace.actionOccursAt f i)
    (name : f.name = m.name s) (hit : a.has (atArg f m.slot)) (ep : Rule × Fact TheoryTerm)
    (he : ep ∈ T.producers s.state) {σ} (fire : FiringAt T ex.trace i ep.1 σ) : a.has (atArg (ep.2.inst E σ) 5) := by
  obtain ⟨r,rr,cs⟩ := List.mem_flatMap.mp he
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp cs
  obtain ⟨act,hact,eq⟩ := List.mem_map.mp (fire.actionsAt seen)
  have matched : act ∈ r.actions.filter (·.name == m.name s) := List.mem_filter.mpr
    ⟨hact,beq_iff_eq.mpr ((congrArg Fact.name eq).trans name)⟩
  have check : rules.all (coherent s m) = true := by cases s <;> cases m <;> decide +kernel
  have raw := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check r rr) act matched) c hc)
  have ground := congrArg (Option.map (fun x : TheoryTerm => cls (x.inst σ))) raw
  have fields : (act.inst E σ).args[m.slot]? = (c.inst E σ).args[5]? := by
    simpa only [Fact.inst,List.getElem?_map] using ground
  rw [← eq] at hit
  have e : atArg (act.inst E σ) m.slot = atArg (c.inst E σ) 5 := congrArg (fun x : Option Q => x.getD (cls (.fresh 0))) fields
  exact e ▸ hit

private theorem alreadyStarted {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (c : Start ex)
    {t r σ} (fire : FiringAt T ex.trace t r σ) (slot : Fact TheoryTerm) (mem : slot ∈ r.premises)
    (fresh : slot.inst E σ = row "Fr" [sid c.env]) : time c.index = t := by
  have used : row "Fr" [sid c.env] ∈ (r.inst E σ).premises := by
    rw [← fresh]
    exact List.mem_map_of_mem (f := Fact.inst E σ) mem
  exact fire.timeOfFreshAction (by decide +kernel) used 0
    (by change rules.all (·.freshArgument "CreateDynamicState" 0) = true; decide +kernel) rfl (c.seen valid)

/-- A live honest endpoint has one linear state per session. Once a root
contains the designated leaf, later local sends and receives retain it. -/
theorem later {ex : Exe} (valid : ex.Valid T.sig T.protocolAndDeductionRules) (a : Marker ex) (side : Side) (m : Moment)
    {i j : Rat} {f} (seen : ex.trace.actionOccursAt f i) (name : f.name = m.name side)
    (c : Start ex) (started : time c.index ≤ i) (atStart : f.args[0]? = some (sid c.env))
    (protectedRoot : a.has (atArg f m.slot)) {r σ} (fire : FiringAt T ex.trace j r σ) (lt : i < j)
    (p : Fact TheoryTerm) (mem : p ∈ r.premises) (isState : p.name = side.state) (linear : p.persistent = false)
    (id : (p.inst E σ).args[0]? = some (sid c.env)) : a.has (atArg (p.inst E σ) 5) := by
  have ev : IndexedBudget.field (events side m) f = some (sid c.env) := by
    simpa only [IndexedBudget.field,events,name,List.lookup_cons_self,Option.bind_some] using atStart
  have sel : IndexedBudget.field (states side) (p.inst E σ) = some (sid c.env) := by
    simpa only [IndexedBudget.field,states,Fact.inst,isState,List.lookup_cons_self,Option.bind_some] using id
  apply fire.linearInterval (states side) (events side m) (sid c.env) side.state (fun row => a.has (atArg row 5))
    (by decide +kernel) (by cases side <;> decide +kernel) (by cases side <;> cases m <;> decide +kernel)
    seen ev (fun ep he _ h _ => base a side m seen name protectedRoot ep he h) _ lt (Std.le_refl _) p mem isState linear sel
  intro ep he u τ src earlier _ key ih
  cases side with
  | a =>
    change ep ∈ [(R[2],R[2].conclusions[0]),(R[3],R[3].conclusions[0]),(R[6],R[6].conclusions[0]),(R[8],R[8].conclusions[0]),(R[10],R[10].conclusions[1]),(R[21],R[21].conclusions[0])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · have h : sid τ = sid c.env := Option.some.inj key
      have impossible := alreadyStarted valid c src R[2].premises[4] (List.getElem_mem ..)
        (show _ = row "Fr" [sid c.env] by rw [← h]; rfl)
      exact (Rat.not_lt.mpr started (impossible ▸ earlier)).elim
    · apply (a.pair ..).mpr; apply Or.inl
      exact ih R[3].premises[0] (List.getElem_mem ..) rfl rfl key
    · apply (a.pair ..).mpr; apply Or.inl
      exact ih R[6].premises[0] (List.getElem_mem ..) rfl rfl key
    · have h : sid τ = sid c.env := Option.some.inj key
      have impossible := alreadyStarted valid c src R[8].premises[4] (List.getElem_mem ..)
        (show _ = row "Fr" [sid c.env] by rw [← h]; rfl)
      exact (Rat.not_lt.mpr started (impossible ▸ earlier)).elim
    · exact ih R[10].premises[0] (List.getElem_mem ..) rfl rfl key
    · apply (a.pair ..).mpr; apply Or.inl
      exact ih R[21].premises[0] (List.getElem_mem ..) rfl rfl key
  | b =>
    change ep ∈ [(R[2],R[2].conclusions[1]),(R[4],R[4].conclusions[0]),(R[5],R[5].conclusions[0]),(R[9],R[9].conclusions[0]),(R[11],R[11].conclusions[1]),(R[20],R[20].conclusions[0])] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · have h : sid τ = sid c.env := Option.some.inj key
      have impossible := alreadyStarted valid c src R[2].premises[4] (List.getElem_mem ..)
        (show _ = row "Fr" [sid c.env] by rw [← h]; rfl)
      exact (Rat.not_lt.mpr started (impossible ▸ earlier)).elim
    · apply (a.pair ..).mpr; apply Or.inl
      exact ih R[4].premises[0] (List.getElem_mem ..) rfl rfl key
    · apply (a.pair ..).mpr; apply Or.inl
      exact ih R[5].premises[0] (List.getElem_mem ..) rfl rfl key
    · have h : sid τ = sid c.env := Option.some.inj key
      have impossible := alreadyStarted valid c src R[9].premises[4] (List.getElem_mem ..)
        (show _ = row "Fr" [sid c.env] by rw [← h]; rfl)
      exact (Rat.not_lt.mpr started (impossible ▸ earlier)).elim
    · exact ih R[11].premises[0] (List.getElem_mem ..) rfl rfl key
    · apply (a.pair ..).mpr; apply Or.inl
      exact ih R[20].premises[0] (List.getElem_mem ..) rfl rfl key

end Proposal.RootContinuity
