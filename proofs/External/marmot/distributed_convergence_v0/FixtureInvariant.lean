import External.marmot.distributed_convergence_v0.FixtureData
import TamarinDyLean.ProtocolProofs.FreshDetermines

namespace distributed_convergence_v0.Fixtures
open Tamarin.Semantics FiniteRows

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

abbrev E := distributed_convergence_v0.deep.sig.equations
abbrev cls := Msg.cls (FreshValue := FV) (PublicConstant := PV) E

theorem lit_inj (a b : String) (same : lit (F := FV) (P := PV) (E := E) a = lit b) : a = b := by
  apply String.toByteArray_inj.mp
  by_cases eq : a.toUTF8 = b.toUTF8
  · exact eq
  · exact (different_tags a b eq same).elim

private def allRules := distributed_convergence_v0.deep.protocolAndDeductionRules ++ [freshRule]
private def classified (r : Rule) := passive tracked r || cases.any (initializes ⟨"run", .fresh⟩ r) || ordinary tracked ⟨"run", .msg⟩ r
private def closedCase (c : Fixture) := allRules.all (fun r => !ordinary tracked ⟨"run", .msg⟩ r || closed c.rows r)

private theorem classifiedAll : allRules.all classified = true := by decide +kernel

private theorem closed0 : closedCase case0 = true := by decide +kernel
private theorem closed1 : closedCase case1 = true := by decide +kernel
private theorem closed2 : closedCase case2 = true := by decide +kernel
private theorem closed3 : closedCase case3 = true := by decide +kernel
private theorem closed4 : closedCase case4 = true := by decide +kernel
private theorem closed5 : closedCase case5 = true := by decide +kernel
private theorem closed6 : closedCase case6 = true := by decide +kernel
private theorem closed7 : closedCase case7 = true := by decide +kernel
private theorem closed8 : closedCase case8 = true := by decide +kernel
private theorem closed9 : closedCase case9 = true := by decide +kernel
private theorem closed10 : closedCase case10 = true := by decide +kernel
private theorem closed11 : closedCase case11 = true := by decide +kernel
private theorem closed12 : closedCase case12 = true := by decide +kernel
private theorem closed13 : closedCase case13 = true := by decide +kernel
private theorem closed14 : closedCase case14 = true := by decide +kernel
private theorem closed15 : closedCase case15 = true := by decide +kernel
private theorem closed16 : closedCase case16 = true := by decide +kernel
private theorem closed17 : closedCase case17 = true := by decide +kernel
private theorem closed18 : closedCase case18 = true := by decide +kernel
private theorem closed19 : closedCase case19 = true := by decide +kernel
private theorem closed20 : closedCase case20 = true := by decide +kernel
private theorem closed21 : closedCase case21 = true := by decide +kernel
private theorem closed22 : closedCase case22 = true := by decide +kernel
private theorem closed23 : closedCase case23 = true := by decide +kernel

private theorem closedAll : cases.all closedCase = true := by
  simp only [cases, List.all_cons, List.all_nil, closed0, closed1, closed2, closed3, closed4, closed5, closed6, closed7, closed8, closed9, closed10, closed11, closed12, closed13, closed14, closed15, closed16, closed17, closed18, closed19, closed20, closed21, closed22, closed23]
  rfl

theorem unique {tr : Trace FV PV E}
    (valid : IsTrace distributed_convergence_v0.deep.sig distributed_convergence_v0.deep.protocolAndDeductionRules tr)
    (run : MsgE FV PV E) (c : Fixture) (hc : c ∈ cases) (d : Fixture) (hd : d ∈ cases)
    (first : c.Realized tr run) (second : d.Realized tr run) : c = d := by
  have tags : cases.all (fun x => x.initial.contains ⟨"Scenario", false, [x.tag]⟩) = true := by decide +kernel
  obtain ⟨t, seen⟩ := first _ (List.contains_iff_mem.mp (List.all_eq_true.mp tags c hc))
  obtain ⟨u, seen'⟩ := second _ (List.contains_iff_mem.mp (List.all_eq_true.mp tags d hd))
  have same := Theory.action_determined_by_fresh valid (by decide +kernel) "Scenario" (by decide +kernel)
    run (f := Row.atRun ⟨"Scenario", false, [c.tag]⟩ run) (h := Row.atRun ⟨"Scenario", false, [d.tag]⟩ run)
    rfl rfl (fun g gi hm => hm.elim
      (fun h => consumes_fresh_argument gi h 0 (by change allRules.all (·.freshArgument "Scenario" 0) = true; decide +kernel) rfl)
      (fun h => consumes_fresh_argument gi h 0 (by change allRules.all (·.freshArgument "Scenario" 0) = true; decide +kernel) rfl)) seen seen'
  have args := congrArg Fact.args same
  change [run, lit c.tag] = [run, lit d.tag] at args
  have tagsEq := lit_inj c.tag d.tag ((List.cons.inj (List.cons.inj args).2).1)
  have different : cases.all (fun x => cases.all (fun y => x.tag != y.tag || x == y)) = true := by decide +kernel
  have := List.all_eq_true.mp (List.all_eq_true.mp different c hc) d hd
  simpa [tagsEq] using this

theorem covered {tr : Trace FV PV E}
    (valid : IsTrace distributed_convergence_v0.deep.sig distributed_convergence_v0.deep.protocolAndDeductionRules tr)
    {f : GFact FV PV E} {t : Rat} (seen : tr.actionOccursAt f t) (name : f.name ∈ tracked)
    {run : MsgE FV PV E} (head : f.args.head? = some run) : Covered cases tr run f :=
  coverage cases tracked ⟨"run", .fresh⟩ ⟨"run", .msg⟩ lit_inj classifiedAll
    (fun c hc r hr ord => by
      have proof := List.all_eq_true.mp (List.all_eq_true.mp closedAll c hc) r hr
      simpa [ord] using proof)
    valid (unique valid) seen name head

end distributed_convergence_v0.Fixtures
