-- The replay of Tamarin's trace for lemma `noninjectiveagreement_B` of `examples/features/auto-sources/spore/AS_Concrete_RPC.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.auto_sources.spore.AS_Concrete_RPC.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.auto_sources.spore.AS_Concrete_RPC.ReplayModel

set_option tamarin.corpusLemmas true

namespace BanConcreteAndrewSecureRPC.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"sk", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"na", .fresh⟩, .fresh 4), (⟨"sk", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$B"), (⟨"B", .pub⟩, .pub "$A")]
def i2 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [3])⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "pair" [.pub "1", .app "pair" [.pub "$A", .fresh 4]] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"kabp", .fresh⟩, .fresh 10), (⟨"sk", .fresh⟩, .fresh 0), (⟨"na", .msg⟩, .fresh 4), (⟨"x", .msg⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i4 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [9, 2])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "2", .app "pair" [.fresh 4, .fresh 10]], .fresh 0] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"na", .fresh⟩, .fresh 4), (⟨"sk", .fresh⟩, .fresh 0), (⟨"kabp", .msg⟩, .fresh 10), (⟨"A", .pub⟩, .pub "$B"), (⟨"B", .pub⟩, .pub "$A")]
def i6 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [3, 6, 15])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "3", .fresh 4], .fresh 10] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"kabp", .fresh⟩, .fresh 10), (⟨"nb", .fresh⟩, .fresh 21), (⟨"sk", .fresh⟩, .fresh 0), (⟨"na", .msg⟩, .fresh 4), (⟨"x", .msg⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i8 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [12, 20, 2])⟩
def s8 : ExecTrace := runStep transition s7 i8

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig BanConcreteAndrewSecureRPC.Create_Key.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig BanConcreteAndrewSecureRPC.A_1.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "pair" [.pub "1", .app "pair" [.pub "$A", .app "snd" [.app "snd" [.sent 7]]]]) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig BanConcreteAndrewSecureRPC.B_1.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.sent 13) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig BanConcreteAndrewSecureRPC.A_2.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.sent 18) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig BanConcreteAndrewSecureRPC.B_2.deep bs8 (by native_decide) (by native_decide))

theorem reachable : s8.Reachable transition := r8

theorem linear : Linear TamarinDyLean.DFact s8 := linear_of_nodup s8 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s8).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s8 BanConcreteAndrewSecureRPC.noninjectiveagreement_B.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s8))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s8 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ BanConcreteAndrewSecureRPC.noninjectiveagreement_B := fun h => TamarinDyLean.ev_false (actionAt_iff s8) (by native_decide) (((semantics_iff BanConcreteAndrewSecureRPC.noninjectiveagreement_B.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s8 reachable linear restrictions_hold)
end BanConcreteAndrewSecureRPC.Replay
