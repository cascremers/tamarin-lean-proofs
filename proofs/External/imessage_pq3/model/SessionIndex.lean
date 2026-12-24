import External.imessage_pq3.model.ReplaySetup
import TamarinDyLean.ProtocolProofs.FreshAction
import TamarinDyLean.ProtocolProofs.NaturalArguments
import TamarinDyLean.ProtocolProofs.RuleOccurrence

namespace iMessagePQ3.SessionIndex
open Tamarin.Semantics

abbrev sourceTheory := iMessagePQ3.deep
abbrev E := sourceTheory.sig.equations
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev one : Msg FV PV := .app "%1" []

private theorem signatureOK : TamarinDyLean.SigOK sourceTheory.sig :=
  TamarinDyLean.SigOK.of_fragment Replay.bytes_disjoint Replay.confluent
    (TamarinDyLean.parts_of_report Replay.fragment).1

private theorem later {σ : GSubst FV PV} (sorted : σ.RespectsSorts sourceTheory.sig) :
    cls (.app "%+" [σ ⟨"i",.nat⟩, one]) ≠ cls one :=
  TamarinDyLean.natural_sum_ne_one signatureOK rfl (sorted ⟨"i",.nat⟩) .one

/-- Precisely the two session-start rules can emit a session index of one.
Both allocate the session identifier with a linear fresh premise. -/
theorem consumes {g : GroundRuleInstance FV PV E}
    (inst : IsGroundInstance sourceTheory.sig (sourceTheory.protocolAndDeductionRules ++ [freshRule]) g)
    {session a b} (act : ⟨"SessionInfo",false,[session,cls one,a,b]⟩ ∈ g.actions) :
    ⟨"Fr",false,[session]⟩ ∈ g.premises := by
  obtain ⟨r,hr,σ,sorted,rfl⟩ := inst
  obtain ⟨p,hp,equal⟩ := List.mem_map.mp act
  have name : p.name = "SessionInfo" := congrArg Fact.name equal
  have emitter : (r,p) ∈ sourceTheory.emitters "SessionInfo" :=
    List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,beq_iff_eq.mpr name⟩,rfl⟩⟩
  let R := sourceTheory.rules
  change (r,p) ∈ [(R[12],R[12].actions[1]),(R[13],R[13].actions[1]),(R[14],R[14].actions[7]),
    (R[15],R[15].actions[5]),(R[18],R[18].actions[1]),(R[19],R[19].actions[1]),
    (R[20],R[20].actions[5]),(R[21],R[21].actions[6])] at emitter
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at emitter
  rcases emitter with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals first
    | exact (later sorted (Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[1]?) equal))).elim
    | have key : cls (σ ⟨"id",.fresh⟩) = session :=
        Option.some.inj (congrArg (fun f : GFact FV PV E => f.args[0]?) equal)
      rw [← key]
      apply List.mem_map.mpr
      exact ⟨⟨"Fr",false,[.var ⟨"id",.fresh⟩]⟩, by decide +kernel, rfl⟩

end iMessagePQ3.SessionIndex

