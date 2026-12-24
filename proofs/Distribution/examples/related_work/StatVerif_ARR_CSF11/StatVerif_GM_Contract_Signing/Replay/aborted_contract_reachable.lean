-- The replay of Tamarin's trace for lemma `aborted_contract_reachable` of `examples/related_work/StatVerif_ARR_CSF11/StatVerif_GM_Contract_Signing.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.related_work.StatVerif_ARR_CSF11.StatVerif_GM_Contract_Signing.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.related_work.StatVerif_ARR_CSF11.StatVerif_GM_Contract_Signing.ReplayModel

set_option tamarin.corpusLemmas true

namespace StatVerif_GM_Contract_Signing.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"seed", .msg⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"seed", .msg⟩, .fresh 4)]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "abort", .app "pair" [.pub "?ct", .app "pair" [.app "pk" [.pub "?sk1"], .app "pair" [.app "pk" [.fresh 4], .app "pcs" [.app "sign_u" [.pub "?sk1", .pub "?ct"], .app "pk" [.fresh 4], .app "pk" [.fresh 0]]]]]] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ct", .msg⟩, .pub "?ct"), (⟨"pcsig1", .msg⟩, .app "pcs" [.app "sign_u" [.pub "?sk1", .pub "?ct"], .app "pk" [.fresh 4], .app "pk" [.fresh 0]]), (⟨"pk1", .msg⟩, .app "pk" [.pub "?sk1"]), (⟨"pk2", .msg⟩, .app "pk" [.fresh 4]), (⟨"skT", .msg⟩, .fresh 0)]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [2, 9])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "sign_u" [.fresh 0, .app "pcs" [.app "sign_u" [.pub "?sk1", .pub "?ct"], .app "pk" [.fresh 4], .app "pk" [.fresh 0]]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"ct", .msg⟩, .pub "?ct"), (⟨"sk1", .msg⟩, .pub "?sk1"), (⟨"skT", .msg⟩, .fresh 0), (⟨"ysk", .msg⟩, .fresh 4)]
def i6 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [13, 2])⟩
def s6 : ExecTrace := runStep transition s5 i6

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig StatVerif_GM_Contract_Signing.Setup_TTP.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig StatVerif_GM_Contract_Signing.Setup_TTP.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "pair" [.pub "abort", .app "pair" [.pub "?ct", .app "pair" [.app "pk" [.pub "?sk1"], .app "pair" [.sent 7, .app "pcs" [.app "sign_u" [.pub "?sk1", .pub "?ct"], .sent 7, .sent 3]]]]]) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig StatVerif_GM_Contract_Signing.Abort1.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.sent 11) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig StatVerif_GM_Contract_Signing.Witness_Aborted.deep bs6 (by native_decide) (by native_decide))

theorem reachable : s6.Reachable transition := r6

theorem linear : Linear TamarinDyLean.DFact s6 := linear_of_nodup s6 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s6).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s6 StatVerif_GM_Contract_Signing.aborted_contract_reachable.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s6))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s6 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : StatVerif_GM_Contract_Signing.aborted_contract_reachable := (semantics_iff StatVerif_GM_Contract_Signing.aborted_contract_reachable.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s6, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s6) (by native_decide)⟩
end StatVerif_GM_Contract_Signing.Replay
