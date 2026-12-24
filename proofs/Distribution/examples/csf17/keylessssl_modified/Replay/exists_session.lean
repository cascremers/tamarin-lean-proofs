-- The replay of Tamarin's trace for lemma `exists_session` of `examples/csf17/keylessssl-modified.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.csf17.keylessssl_modified.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.csf17.keylessssl_modified.ReplayModel

set_option tamarin.corpusLemmas true

namespace Keyless_SSL_Modified.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 4)]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 8), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"ltkB", .fresh⟩, .fresh 4)]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [2, 6])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 11)]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 15), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"ltkB", .fresh⟩, .fresh 11)]
def i5 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [2, 13])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 15), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"nc", .fresh⟩, .fresh 18), (⟨"cc", .msg⟩, .pub "0"), (⟨"pkB", .msg⟩, .app "pk" [.fresh 11])]
def i6 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [17])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 22)]
def i7 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 26), (⟨"ltkA", .fresh⟩, .fresh 4), (⟨"ltkB", .fresh⟩, .fresh 22)]
def i8 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [6, 24])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 26), (⟨"ltkA", .fresh⟩, .fresh 4), (⟨"nc", .fresh⟩, .fresh 29), (⟨"cc", .msg⟩, .pub "0"), (⟨"pkB", .msg⟩, .app "pk" [.fresh 22])]
def i9 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [28])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 33), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"ltkB", .fresh⟩, .fresh 4)]
def i10 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [2, 6])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 8), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"nc", .fresh⟩, .fresh 36), (⟨"cc", .msg⟩, .pub "0"), (⟨"pkB", .msg⟩, .app "pk" [.fresh 4])]
def i11 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [10])⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 36]]] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 33), (⟨"ltkB", .fresh⟩, .fresh 4), (⟨"nw", .fresh⟩, .fresh 42), (⟨"cw", .msg⟩, .pub "0"), (⟨"nc", .msg⟩, .fresh 36), (⟨"pkA", .msg⟩, .app "pk" [.fresh 0])]
def i13 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [35, 41])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]], .app "sign" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]], .fresh 4]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 8), (⟨"inj", .fresh⟩, .fresh 48), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"cc", .msg⟩, .pub "0"), (⟨"nc", .msg⟩, .fresh 36), (⟨"nw", .msg⟩, .fresh 42), (⟨"pkB", .msg⟩, .app "pk" [.fresh 4]), (⟨"sig", .msg⟩, .app "sign" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]], .fresh 4])]
def i15 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [38, 47])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "3", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 36]]], .app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]]]], .app "S" [.pub "0"]]]]], .app "sign" [.app "pair" [.pub "3", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 36]]], .app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]]]], .app "S" [.pub "0"]]]]], .fresh 0]] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 33), (⟨"ltkB", .fresh⟩, .fresh 4), (⟨"cw", .msg⟩, .pub "0"), (⟨"nc", .msg⟩, .fresh 36), (⟨"nw", .msg⟩, .fresh 42), (⟨"pkA", .msg⟩, .app "pk" [.fresh 0]), (⟨"scc", .msg⟩, .app "S" [.pub "0"]), (⟨"sig", .msg⟩, .app "sign" [.app "pair" [.pub "3", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 36]]], .app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]]]], .app "S" [.pub "0"]]]]], .fresh 0])]
def i17 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [44, 53])⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "4", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 36]]], .app "pair" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]], .app "pair" [.pub "3", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 36]]], .app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]]]], .app "S" [.pub "0"]]]]]]]]]]], .app "sign" [.app "pair" [.pub "4", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 36]]], .app "pair" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]], .app "pair" [.pub "3", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 36]]], .app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]]]], .app "S" [.pub "0"]]]]]]]]]]], .fresh 4]] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 8), (⟨"inj", .fresh⟩, .fresh 48), (⟨"injc", .fresh⟩, .fresh 59), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"nc", .msg⟩, .fresh 36), (⟨"nw", .msg⟩, .fresh 42), (⟨"pkB", .msg⟩, .app "pk" [.fresh 4]), (⟨"scc", .msg⟩, .app "S" [.pub "0"]), (⟨"sig", .msg⟩, .app "sign" [.app "pair" [.pub "4", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 36]]], .app "pair" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]], .app "pair" [.pub "3", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "h" [.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .fresh 36]]], .app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.fresh 36, .fresh 42]]]]]], .app "S" [.pub "0"]]]]]]]]]]], .fresh 4])]
def i19 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [50, 58])⟩
def s19 : ExecTrace := runStep transition s18 i19

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.RegisterKey.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.RegisterKey.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.BindState_C.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.RegisterKey.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.BindState_C.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.C_0.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.RegisterKey.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.BindState_C.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.C_0.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.BindState_W.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.C_0.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.app "pair" [.pub "1", .app "pair" [.app "fst" [.app "snd" [.sent 21]], .app "pair" [.app "fst" [.app "snd" [.sent 32]], .app "snd" [.app "snd" [.app "snd" [.sent 39]]]]]]) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.W_0.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.app "pair" [.app "pair" [.pub "2", .app "pair" [.app "fst" [.app "snd" [.sent 32]], .app "pair" [.app "fst" [.app "snd" [.sent 21]], .app "pair" [.app "snd" [.app "snd" [.app "snd" [.sent 39]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 45]]]]]]]]], .app "snd" [.sent 45]]) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.C_1.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.app "pair" [.app "pair" [.pub "3", .app "pair" [.app "fst" [.app "snd" [.sent 21]], .app "pair" [.app "fst" [.app "snd" [.sent 32]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 51]]]]], .app "S" [.pub "0"]]]]], .app "snd" [.sent 51]]) _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.W_session.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.app "pair" [.app "pair" [.pub "4", .app "pair" [.app "fst" [.app "snd" [.sent 32]], .app "pair" [.app "fst" [.app "snd" [.sent 21]], .app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 56]]]]]]], .app "snd" [.sent 56]]) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig Keyless_SSL_Modified.C_2.deep bs19 (by native_decide) (by native_decide))

theorem reachable : s19.Reachable transition := r19

theorem linear : Linear TamarinDyLean.DFact s19 := linear_of_nodup s19 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s19).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s19 Keyless_SSL_Modified.exists_session.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s19))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s19 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : Keyless_SSL_Modified.exists_session := (semantics_iff Keyless_SSL_Modified.exists_session.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s19, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s19) (by native_decide)⟩
end Keyless_SSL_Modified.Replay
