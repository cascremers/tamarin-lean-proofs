-- The replay of Tamarin's trace for lemma `session_key_setup_possible` of `examples/classic/TLS_Handshake.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.classic.TLS_Handshake.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.classic.TLS_Handshake.ReplayModel

set_option tamarin.corpusLemmas true

namespace TLS_Handshake.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"nc", .fresh⟩, .fresh 0), (⟨"sid", .fresh⟩, .fresh 1), (⟨"C", .pub⟩, .pub "$C"), (⟨"pc", .pub⟩, .pub "$pc")]
def i1 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 5), (⟨"A", .pub⟩, .pub "$A")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 10), (⟨"A", .pub⟩, .pub "$C")]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "$C", .app "pair" [.fresh 0, .app "pair" [.fresh 1, .pub "$pc"]]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ns", .fresh⟩, .fresh 17), (⟨"nc", .msg⟩, .fresh 0), (⟨"pc", .msg⟩, .pub "$pc"), (⟨"sid", .msg⟩, .fresh 1), (⟨"C", .pub⟩, .pub "$C"), (⟨"S", .pub⟩, .pub "$A"), (⟨"ps", .pub⟩, .pub "$ps")]
def i5 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [16])⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.app "pair" [.pub "$A", .app "pair" [.fresh 17, .app "pair" [.fresh 1, .pub "$ps"]]] : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"pms", .fresh⟩, .fresh 23), (⟨"C", .msg⟩, .pub "$C"), (⟨"S", .msg⟩, .pub "$A"), (⟨"ltkC", .msg⟩, .fresh 10), (⟨"nc", .msg⟩, .fresh 0), (⟨"ns", .msg⟩, .fresh 17), (⟨"pc", .msg⟩, .pub "$pc"), (⟨"pkS", .msg⟩, .app "pk" [.fresh 5]), (⟨"ps", .msg⟩, .pub "$ps"), (⟨"sid", .msg⟩, .fresh 1)]
def i7 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [3, 22, 8, 12])⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.app "pair" [.app "aenc" [.app "pair" [.pub "31", .fresh 23], .app "pk" [.fresh 5]], .app "pair" [.app "sign" [.app "pair" [.pub "32", .app "h" [.app "pair" [.pub "32", .app "pair" [.fresh 17, .app "pair" [.pub "$A", .fresh 23]]]]], .fresh 10], .app "senc" [.app "pair" [.pub "33", .app "pair" [.fresh 1, .app "pair" [.app "PRF" [.app "pair" [.fresh 23, .app "pair" [.fresh 0, .fresh 17]]], .app "pair" [.fresh 0, .app "pair" [.pub "$pc", .app "pair" [.pub "$C", .app "pair" [.fresh 17, .app "pair" [.pub "$ps", .pub "$A"]]]]]]]], .app "h" [.app "pair" [.pub "clientKey", .app "pair" [.fresh 0, .app "pair" [.fresh 17, .app "PRF" [.app "pair" [.fresh 23, .app "pair" [.fresh 0, .fresh 17]]]]]]]]]] : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"C", .msg⟩, .pub "$C"), (⟨"S", .msg⟩, .pub "$A"), (⟨"ltkS", .msg⟩, .fresh 5), (⟨"nc", .msg⟩, .fresh 0), (⟨"ns", .msg⟩, .fresh 17), (⟨"pc", .msg⟩, .pub "$pc"), (⟨"pkC", .msg⟩, .app "pk" [.fresh 10]), (⟨"pms", .msg⟩, .fresh 23), (⟨"ps", .msg⟩, .pub "$ps"), (⟨"sid", .msg⟩, .fresh 1), (⟨"signature", .msg⟩, .app "sign" [.app "pair" [.pub "32", .app "h" [.app "pair" [.pub "32", .app "pair" [.fresh 17, .app "pair" [.pub "$A", .fresh 23]]]]], .fresh 10])]
def i9 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [19, 28, 13, 7])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "senc" [.app "pair" [.pub "4", .app "pair" [.fresh 1, .app "pair" [.app "PRF" [.app "pair" [.fresh 23, .app "pair" [.fresh 0, .fresh 17]]], .app "pair" [.fresh 0, .app "pair" [.pub "$pc", .app "pair" [.pub "$C", .app "pair" [.fresh 17, .app "pair" [.pub "$ps", .pub "$A"]]]]]]]], .app "h" [.app "pair" [.pub "serverKey", .app "pair" [.fresh 0, .app "pair" [.fresh 17, .app "PRF" [.app "pair" [.fresh 23, .app "pair" [.fresh 0, .fresh 17]]]]]]]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"C", .msg⟩, .pub "$C"), (⟨"S", .msg⟩, .pub "$A"), (⟨"nc", .msg⟩, .fresh 0), (⟨"ns", .msg⟩, .fresh 17), (⟨"pc", .msg⟩, .pub "$pc"), (⟨"pms", .msg⟩, .fresh 23), (⟨"ps", .msg⟩, .pub "$ps"), (⟨"sid", .msg⟩, .fresh 1)]
def i11 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [25, 32])⟩
def s11 : ExecTrace := runStep transition s10 i11

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig TLS_Handshake.C_1.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig TLS_Handshake.Register_pk.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig TLS_Handshake.Register_pk.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "$C", .app "pair" [.app "fst" [.app "snd" [.sent 4]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 4]]], .pub "$pc"]]]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig TLS_Handshake.S_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.app "pair" [.pub "$A", .app "pair" [.app "fst" [.app "snd" [.sent 20]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 4]]], .pub "$ps"]]]) _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig TLS_Handshake.C_2.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.app "pair" [.app "fst" [.sent 26], .app "pair" [.app "fst" [.app "snd" [.sent 26]], .app "snd" [.app "snd" [.sent 26]]]]) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig TLS_Handshake.S_2.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.sent 30) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig TLS_Handshake.C_3.deep bs11 (by native_decide) (by native_decide))

theorem reachable : s11.Reachable transition := r11

theorem linear : Linear TamarinDyLean.DFact s11 := linear_of_nodup s11 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s11).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s11 TLS_Handshake.session_key_setup_possible.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s11))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s11 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : TLS_Handshake.session_key_setup_possible := (semantics_iff TLS_Handshake.session_key_setup_possible.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s11, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s11) (by native_decide)⟩
end TLS_Handshake.Replay
