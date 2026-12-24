import External.marmot.distributed_convergence_v0.FixtureInvariant
import TamarinDyLean.ProtocolProofs.PremiseOrigin

namespace distributed_convergence_v0.Selection
open Tamarin.Semantics Fixtures FiniteRows

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev sourceTheory := distributed_convergence_v0.deep
abbrev Q := MsgE FV PV E
abbrev M := Msg FV PV

def comparisonReasons : List String := ["committer_tie", "digest_tie", "effective_depth", "priority_tie", "quorum_tie", "witness_score_tie"]

theorem forReason {tr : Trace FV PV E}
    (valid : IsTrace sourceTheory.sig sourceTheory.protocolAndDeductionRules tr)
    {t : Rat} (tag : String) (special : tag ∉ comparisonReasons) {run client branch : Q}
    (seen : tr.actionOccursAt ⟨"Selected",false,[run,client,branch,lit tag]⟩ t) :
    ∃ ep ∈ (sourceTheory.emitters "Selected").filter (fun ep => publicArgument ep.2 3 == some tag),
      ∃ σ, FiringAt sourceTheory tr t ep.1 σ ∧ (ep.2.inst E σ).args = [run,client,branch,lit tag] := by
  obtain ⟨ep, he, σ, fire, same⟩ := Theory.firing_of_action valid seen
  have args := congrArg (fun f : GFact FV PV E => f.args) same
  have field := congrArg (fun xs : List Q => xs[3]?) args
  refine ⟨ep,List.mem_filter.mpr ⟨he,?_⟩,σ,fire,args⟩
  apply beq_iff_eq.mpr
  change ep ∈ [(sourceTheory.rules[46], sourceTheory.rules[46].actions[0]), (sourceTheory.rules[47], sourceTheory.rules[47].actions[0]), (sourceTheory.rules[48], sourceTheory.rules[48].actions[0]), (sourceTheory.rules[49], sourceTheory.rules[49].actions[0]), (sourceTheory.rules[50], sourceTheory.rules[50].actions[0]), (sourceTheory.rules[51], sourceTheory.rules[51].actions[0]), (sourceTheory.rules[52], sourceTheory.rules[52].actions[0])] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact congrArg some (lit_inj "three_branch_max" tag (Option.some.inj field))
  · exact congrArg some (lit_inj "three_branch_max" tag (Option.some.inj field))
  · exact congrArg some (lit_inj "three_branch_max" tag (Option.some.inj field))
  · exact congrArg some (lit_inj "opponent_ineligible" tag (Option.some.inj field))
  · exact congrArg some (lit_inj "opponent_ineligible" tag (Option.some.inj field))
  · obtain ⟨s, allowed, eq⟩ := fire.allowedLabel sourceTheory.rules[51].premises[1] (List.getElem_mem ..) 3 comparisonReasons (by decide +kernel)
    exact (special (lit_inj _ _ (Option.some.inj (eq.symm.trans field)) ▸ allowed)).elim
  · obtain ⟨s, allowed, eq⟩ := fire.allowedLabel sourceTheory.rules[52].premises[1] (List.getElem_mem ..) 3 comparisonReasons (by decide +kernel)
    exact (special (lit_inj _ _ (Option.some.inj (eq.symm.trans field)) ▸ allowed)).elim

end distributed_convergence_v0.Selection
