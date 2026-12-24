-- The replay of Tamarin's trace for lemma `resolved1_contract_reachable` of `examples/related_work/StatVerif_ARR_CSF11/StatVerif_GM_Contract_Signing.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.related_work.StatVerif_ARR_CSF11.StatVerif_GM_Contract_Signing.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.related_work.StatVerif_ARR_CSF11.StatVerif_GM_Contract_Signing.ReplayModel

set_option tamarin.corpusLemmas true

namespace StatVerif_GM_Contract_Signing.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"seed", .msg⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "resolve1", .app "pair" [.pub "?ct", .app "pair" [.app "pk" [.pub "?sk1"], .app "pair" [.app "pk" [.pub "?sk2"], .app "pair" [.app "sign_u" [.pub "?sk1", .pub "?ct"], .app "pcs" [.app "sign_u" [.pub "?sk2", .pub "?ct"], .app "pk" [.pub "?sk1"], .app "pk" [.fresh 0]]]]]]] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ct", .msg⟩, .pub "?ct"), (⟨"pcsig2", .msg⟩, .app "pcs" [.app "sign_u" [.pub "?sk2", .pub "?ct"], .app "pk" [.pub "?sk1"], .app "pk" [.fresh 0]]), (⟨"pk1", .msg⟩, .app "pk" [.pub "?sk1"]), (⟨"pk2", .msg⟩, .app "pk" [.pub "?sk2"]), (⟨"sig1", .msg⟩, .app "sign_u" [.pub "?sk1", .pub "?ct"]), (⟨"skT", .msg⟩, .fresh 0)]
def i3 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [2, 5])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "sign_u" [.fresh 0, .app "pair" [.app "sign_u" [.pub "?sk1", .pub "?ct"], .app "sign_u" [.pub "?sk2", .pub "?ct"]]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ct", .msg⟩, .pub "?ct"), (⟨"sk1", .msg⟩, .pub "?sk1"), (⟨"sk2", .msg⟩, .pub "?sk2"), (⟨"skT", .msg⟩, .fresh 0)]
def i5 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [9, 2])⟩
def s5 : ExecTrace := runStep transition s4 i5

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig StatVerif_GM_Contract_Signing.Setup_TTP.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "resolve1", .app "pair" [.pub "?ct", .app "pair" [.app "pk" [.pub "?sk1"], .app "pair" [.app "pk" [.pub "?sk2"], .app "pair" [.app "sign_u" [.pub "?sk1", .pub "?ct"], .app "pcs" [.app "sign_u" [.pub "?sk2", .pub "?ct"], .app "pk" [.pub "?sk1"], .sent 3]]]]]]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig StatVerif_GM_Contract_Signing.Resolve1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.sent 7) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig StatVerif_GM_Contract_Signing.Witness_Resolved.deep bs5 (by native_decide) (by native_decide))

theorem reachable : s5.Reachable transition := r5

theorem linear : Linear TamarinDyLean.DFact s5 := linear_of_nodup s5 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s5).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s5 StatVerif_GM_Contract_Signing.resolved1_contract_reachable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s5))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s5 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : StatVerif_GM_Contract_Signing.resolved1_contract_reachable := (semantics_iff StatVerif_GM_Contract_Signing.resolved1_contract_reachable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s5, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s5) (by native_decide)⟩
end StatVerif_GM_Contract_Signing.Replay
