import Distribution.examples.sapic.export.States.scytl_voting_system.ReplayModel
import TamarinDyLean.ProtocolProofs.LinearStages
import TamarinDyLean.ProtocolProofs.StateProvenance
import TamarinDyLean.ProtocolProofs.UniqueProducer

namespace Scytl_Voting_System.Safety
open Tamarin.Semantics CausalPredecessor
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

abbrev R := deep.rules
abbrev E := deep.sig.equations
abbrev C := MsgE FV PV E
abbrev M := Msg FV PV
abbrev Q := Msg.cls (FreshValue := FV) (PublicConstant := PV) E
abbrev GS := GSubst FV PV
abbrev Exe := Execution FV PV E
abbrev Valid (ex : Exe) := ex.Valid deep.sig deep.protocolAndDeductionRules
abbrev time (i : Nat) := ((i + 1 : Nat) : Rat)
abbrev IsFire (ex : Exe) (i : Nat) (r : Rule) (σ : GS) := Execution.Fired deep ex i r σ
variable {ex : Exe} (valid : Valid ex)
abbrev one (ex : Exe) (s : String) := LinearStages.Single (T := deep) ex s (fun _ => True)

-- A single initialisation supplies the entire linear setup prefix.
include valid
theorem initial (adm : deep.IsAdmissibleTrace ex.trace) (θ : Valuation FV PV)
    (ht : θ.RespectsSorts deep.sig) : one ex "State_" := by
  let pick := LinearStages.selected (F := FV) (P := PV) (E := E) "State_" (fun _ => True)
  let weight := fun (s : GroundRuleInstance FV PV E × State FV PV E) =>
    s.1.conclusions.countP pick
  have source (i : Nat) (hi : i < ex.seq.length) (pos : 0 < weight ex.seq[i]) :
      ∃ σ, IsFire ex i R[0] σ := by
    obtain ⟨r, hr, σ, hs, eq⟩ := followsSteps_instance valid.2.1 hi
    obtain ⟨f, member, yes⟩ := List.countP_pos_iff.mp pos
    rw [eq] at member
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp member
    have name : c.name = "State_" := by
      apply Classical.byContradiction
      intro hn
      simp [pick,LinearStages.selected,Fact.inst,hn] at yes
    have h : (r,c) ∈ deep.producers "State_" :=
      List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hc,by simp [name]⟩,rfl⟩⟩
    change (r,c) ∈ [(R[0],R[0].conclusions[0])] at h
    obtain ⟨rfl,_⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact ⟨σ,hs,hi,eq⟩
  apply Nat.le_trans (ex.marked_consumption valid pick)
  apply LinearBudget.sum_bound_of_unique_index ex.seq weight
  · intro step member
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp member
    by_cases pos : 0 < weight ex.seq[i]
    · obtain ⟨σ,fire⟩ := source i hi pos
      unfold weight
      rw [fire.same]
      change List.countP pick [_] ≤ 1
      exact Nat.le_trans (List.countP_le_length ..) (Nat.le_refl 1)
    · omega
  · intro i j hi hj left right
    obtain ⟨σ,fire⟩ := source i hi left
    obtain ⟨τ,next⟩ := source j hj right
    have h : time i = time j := adm.2 deep.restrictions[4] (List.getElem_mem ..) θ ht
      (time i) (time j) ⟨(fire.firingAt valid).action _ (.head _), (next.firingAt valid).action _ (.head _)⟩
    unfold time at h
    exact Nat.add_right_cancel (by exact_mod_cast h : i+1=j+1)


theorem setup (adm : deep.IsAdmissibleTrace ex.trace) (θ : Valuation FV PV)
    (ht : θ.RespectsSorts deep.sig) : one ex "State_111111111111111" := by
  have h0 := initial valid adm θ ht
  have h1 : one ex "State_1" := by
    refine LinearStages.transfer (T := deep) valid h0 ?_
    intro ep he _ _ _ _
    change ep ∈ [(R[1],R[1].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel, _, .head _, rfl, rfl, trivial⟩
  have h2 : one ex "State_11" := by
    refine LinearStages.transfer (T := deep) valid h1 ?_
    intro ep he _ _ _ _
    change ep ∈ [(R[2],R[2].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel, _, .head _, rfl, rfl, trivial⟩
  have h3 : one ex "State_111" := by
    refine LinearStages.transfer (T := deep) valid h2 ?_
    intro ep he _ _ _ _
    change ep ∈ [(R[3],R[3].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel, _, .head _, rfl, rfl, trivial⟩
  have h4 : one ex "State_1111" := by
    refine LinearStages.transfer (T := deep) valid h3 ?_
    intro ep he _ _ _ _
    change ep ∈ [(R[4],R[4].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel, _, .head _, rfl, rfl, trivial⟩
  have h5 : one ex "State_11111" := by
    refine LinearStages.transfer (T := deep) valid h4 ?_
    intro ep he _ _ _ _
    change ep ∈ [(R[5],R[5].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel, _, .head _, rfl, rfl, trivial⟩
  have h6 : one ex "State_111111" := by
    refine LinearStages.transfer (T := deep) valid h5 ?_
    intro ep he _ _ _ _
    change ep ∈ [(R[6],R[6].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel, _, .head _, rfl, rfl, trivial⟩
  have h7 : one ex "State_1111111" := by
    refine LinearStages.transfer (T := deep) valid h6 ?_
    intro ep he _ _ _ _
    change ep ∈ [(R[7],R[7].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel, _, .head _, rfl, rfl, trivial⟩
  have h8 : one ex "State_11111111" := by
    refine LinearStages.transfer (T := deep) valid h7 ?_
    intro ep he _ _ _ _
    change ep ∈ [(R[8],R[8].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel, _, .head _, rfl, rfl, trivial⟩
  have h9 : one ex "State_111111111" := by
    refine LinearStages.transfer (T := deep) valid h8 ?_
    intro ep he _ _ _ _
    change ep ∈ [(R[9],R[9].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel, _, .head _, rfl, rfl, trivial⟩
  have h10 : one ex "State_1111111111" := by
    refine LinearStages.transfer (T := deep) valid h9 ?_
    intro ep he _ _ _ _
    change ep ∈ [(R[10],R[10].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel, _, .head _, rfl, rfl, trivial⟩
  have h11 : one ex "State_11111111111" := by
    refine LinearStages.transfer (T := deep) valid h10 ?_
    intro ep he _ _ _ _
    change ep ∈ [(R[11],R[11].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel, _, .head _, rfl, rfl, trivial⟩
  have h12 : one ex "State_111111111111" := by
    refine LinearStages.transfer (T := deep) valid h11 ?_
    intro ep he _ _ _ _
    change ep ∈ [(R[12],R[12].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel, _, .head _, rfl, rfl, trivial⟩
  have h13 : one ex "State_1111111111111" := by
    refine LinearStages.transfer (T := deep) valid h12 ?_
    intro ep he _ _ _ _
    change ep ∈ [(R[13],R[13].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel, _, .head _, rfl, rfl, trivial⟩
  have h14 : one ex "State_11111111111111" := by
    refine LinearStages.transfer (T := deep) valid h13 ?_
    intro ep he _ _ _ _
    change ep ∈ [(R[14],R[14].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel, _, .head _, rfl, rfl, trivial⟩
  have h15 : one ex "State_111111111111111" := by
    refine LinearStages.transfer (T := deep) valid h14 ?_
    intro ep he _ _ _ _
    change ep ∈ [(R[15],R[15].conclusions[0])] at he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨by decide +kernel, _, .head _, rfl, rfl, trivial⟩
  exact h15

abbrev val (σ : GS) (s : String) := σ ⟨s,.msg⟩
abbrev lock (σ : GS) := Q (val σ "lock")
abbrev table (σ : GS) := Q (val σ "locktb.1")

-- Follow the table identifier through the replicated server process.
def tables : List TermProjection :=
  [⟨"State_1111111111111111", false, [.arg 4]⟩,
   ⟨"State_11111111111111112", false, [.arg 4]⟩,
   ⟨"Semistate_111111111111111121", true, [.arg 4]⟩,
   ⟨"State_111111111111111121", false, [.arg 4]⟩,
   ⟨"State_1111111111111111211", false, [.arg 4]⟩,
   ⟨"State_11111111111111112111", false, [.arg 10]⟩,
   ⟨"State_111111111111111121111", false, [.arg 10]⟩,
   ⟨"State_1111111111111111211111", false, [.arg 10]⟩,
   ⟨"State_11111111111111112111111", false, [.arg 10]⟩]

theorem tableSource {i σ} (fire : IsFire ex i R[61] σ) :
    ∃ j τ, IsFire ex j R[16] τ ∧ table τ = table σ := by
  obtain ⟨ep,he,τ,j,_,step,key⟩ := StateProvenance.originIn (T := deep)
    tables [(R[16], R[16].conclusions[0])] (by decide +kernel)
    valid fire R[61].premises[0] (.head _) (k := [table σ]) rfl
  obtain rfl := List.mem_singleton.mp he
  exact ⟨j,τ,step,(List.cons.inj (Option.some.inj key)).1⟩

theorem sameTable (adm : deep.IsAdmissibleTrace ex.trace) (θ : Valuation FV PV)
    (ht : θ.RespectsSorts deep.sig) {i j σ τ}
    (a : IsFire ex i R[61] σ) (b : IsFire ex j R[61] τ) : table σ = table τ := by
  obtain ⟨m,ρ,f,x⟩ := tableSource valid a
  obtain ⟨n,π,g,y⟩ := tableSource valid b
  have eq := LinearStages.unique (T := deep) (setup valid adm θ ht) f g
    (p := R[16].premises[0]) (q := R[16].premises[0]) (.head _) (.head _) rfl rfl rfl rfl trivial trivial
  subst n
  rw [← x, ← y]
  exact congrArg (fun r : GroundRuleInstance FV PV E =>
    (r.conclusions.head?.map Fact.args).getD [] |>.getD 4 (Q (.pub "0".toUTF8))) (f.same.symm.trans g.same)

abbrev tagged (x : C) (args : List C) := args.head? = some x
abbrev only (ex : Exe) (name : String) (x : C) :=
  LinearStages.Single (T := deep) ex name (tagged x)

theorem oneLookup (x : C) : only ex "State_111111111111111121111111" x := by
  refine LinearStages.transfer (T := deep) valid
    (LinearStages.fresh (T := deep) valid (by decide +kernel) x) ?_
  intro ep he _ _ _ key
  change ep ∈ [(R[61], R[61].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨by decide +kernel, _, .tail _ (.head _), rfl, rfl, congrArg (fun z => [z]) (Option.some.inj key)⟩

theorem oneInsert (x : C) : only ex "State_1111111111111111211111112" x := by
  refine LinearStages.transfer (T := deep) valid (oneLookup valid x) ?_
  intro ep he _ _ _ key
  change ep ∈ [(R[63], R[63].conclusions[0])] at he
  obtain rfl := List.mem_singleton.mp he
  exact ⟨by decide +kernel, _, .head _, rfl, rfl, key⟩

end Scytl_Voting_System.Safety
