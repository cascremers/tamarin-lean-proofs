-- The replay of Tamarin's trace for lemma `session_key_setup_possible` of `examples/features/auto-sources/tamarin-repo/classic/NSLPK3_untagged-without-SL-manual.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.auto_sources.tamarin_repo.classic.NSLPK3_untagged_without_SL_manual.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.auto_sources.tamarin_repo.classic.NSLPK3_untagged_without_SL_manual.ReplayModel

set_option tamarin.corpusLemmas true

namespace NSLPK3_untagged.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$I")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 5), (⟨"A", .pub⟩, .pub "$R")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 10), (⟨"A", .pub⟩, .pub "$R")]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ni", .fresh⟩, .fresh 15), (⟨"pkR", .msg⟩, .app "pk" [.fresh 10]), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i4 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [13])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.fresh 15, .pub "$I"], .app "pk" [.fresh 10]] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"nr", .fresh⟩, .fresh 21), (⟨"I", .msg⟩, .pub "$I"), (⟨"ltkR", .msg⟩, .fresh 10), (⟨"ni", .msg⟩, .fresh 15), (⟨"pkI", .msg⟩, .app "pk" [.fresh 0]), (⟨"R", .pub⟩, .pub "$R")]
def i6 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [12, 20, 3])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.fresh 15, .app "pair" [.fresh 21, .pub "$R"]], .app "pk" [.fresh 0]] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"I", .msg⟩, .pub "$I"), (⟨"R", .msg⟩, .pub "$R"), (⟨"ltkI", .msg⟩, .fresh 0), (⟨"ni", .msg⟩, .fresh 15), (⟨"nr", .msg⟩, .fresh 21), (⟨"pkR", .msg⟩, .app "pk" [.fresh 5])]
def i8 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [17, 2, 26, 8])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"A", .msg⟩, .pub "$I"), (⟨"B", .msg⟩, .pub "$R"), (⟨"m", .msg⟩, .fresh 21)]
def i9 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [28])⟩
def s9 : ExecTrace := runStep transition s8 i9

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig NSLPK3_untagged.Register_pk.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig NSLPK3_untagged.Register_pk.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig NSLPK3_untagged.Register_pk.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig NSLPK3_untagged.I_1.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.sent 18) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig NSLPK3_untagged.R_1.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.sent 24) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig NSLPK3_untagged.I_2.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig NSLPK3_untagged.Secrecy_claim.deep bs9 (by native_decide) (by native_decide))

theorem reachable : s9.Reachable transition := r9

theorem linear : Linear TamarinDyLean.DFact s9 := linear_of_nodup s9 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s9).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s9 NSLPK3_untagged.session_key_setup_possible.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s9))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s9 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : NSLPK3_untagged.session_key_setup_possible := (semantics_iff NSLPK3_untagged.session_key_setup_possible.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s9, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s9) (by native_decide)⟩
end NSLPK3_untagged.Replay
