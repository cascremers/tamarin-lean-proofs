-- The replay of Tamarin's trace for lemma `keaplus_responder_key` of `examples/csf12/KEA_plus_AdvKey.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.csf12.KEA_plus_AdvKey.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.csf12.KEA_plus_AdvKey.ReplayModel

set_option tamarin.corpusLemmas true

namespace KEA_plus_AdvKey.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.app "DH_neutral" [] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.app "pair" [.pub "$R", .app "DH_neutral" []] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"lk", .fresh⟩, .fresh 4), (⟨"A", .pub⟩, .pub "$R")]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"lk", .fresh⟩, .fresh 9), (⟨"A", .pub⟩, .pub "$I")]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ekR", .fresh⟩, .fresh 14), (⟨"lkR", .fresh⟩, .fresh 4), (⟨"X", .msg⟩, .app "DH_neutral" []), (⟨"pkI", .msg⟩, .app "exp" [.pub "g", .fresh 9]), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [1, 6, 12])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "exp" [.pub "g", .fresh 14] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ekI", .fresh⟩, .fresh 21), (⟨"lkI", .fresh⟩, .fresh 9), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i7 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [11])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"pk", .msg⟩, .app "DH_neutral" []), (⟨"A", .pub⟩, .pub "$R")]
def i8 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [3])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"ekI", .fresh⟩, .fresh 21), (⟨"lkI", .fresh⟩, .fresh 9), (⟨"Y", .msg⟩, .app "exp" [.pub "g", .fresh 14]), (⟨"hkI", .msg⟩, .app "exp" [.pub "g", .fresh 21]), (⟨"pkR", .msg⟩, .app "DH_neutral" []), (⟨"I", .pub⟩, .pub "$I"), (⟨"R", .pub⟩, .pub "$R")]
def i9 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [23, 20, 27])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"tid", .fresh⟩, .fresh 21), (⟨"k", .msg⟩, .app "h" [.app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 14, .fresh 9]], .app "pair" [.app "DH_neutral" [], .app "pair" [.pub "$I", .pub "$R"]]]])]
def i10 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [29])⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "h" [.app "pair" [.app "exp" [.pub "g", .app "mult" [.fresh 14, .fresh 9]], .app "pair" [.app "DH_neutral" [], .app "pair" [.pub "$I", .pub "$R"]]]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "DH_neutral" []) _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.app "pair" [.pub "$R", .app "DH_neutral" []]) _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig KEA_plus_AdvKey.generate_ltk.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig KEA_plus_AdvKey.generate_ltk.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig KEA_plus_AdvKey.Resp_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.sent 18) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig KEA_plus_AdvKey.Init_1.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig KEA_plus_AdvKey.generate_ltk_adv.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig KEA_plus_AdvKey.Init_2.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig KEA_plus_AdvKey.Sessk_reveal.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.sent 31) _ (by native_decide))

theorem reachable : s11.Reachable transition := r11

theorem linear : Linear TamarinDyLean.DFact s11 := linear_of_nodup s11 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s11).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s11 KEA_plus_AdvKey.keaplus_responder_key.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s11))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s11 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ KEA_plus_AdvKey.keaplus_responder_key := fun h => TamarinDyLean.ev_false (actionAt_iff s11) (by native_decide) (((semantics_iff KEA_plus_AdvKey.keaplus_responder_key.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s11 reachable linear restrictions_hold)
end KEA_plus_AdvKey.Replay
