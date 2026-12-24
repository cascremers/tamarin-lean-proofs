-- The replay of Tamarin's trace for lemma `agreement_B` of `examples/features/auto-sources/spore/CCITT_X509_3.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.features.auto_sources.spore.CCITT_X509_3.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.features.auto_sources.spore.CCITT_X509_3.ReplayModel

set_option tamarin.corpusLemmas true

namespace CcittX509_3.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 0), (⟨"X", .pub⟩, .pub "$X")]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 4), (⟨"X", .pub⟩, .pub "$B")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 8), (⟨"X", .pub⟩, .pub "$B.2")]
def i3 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 8), (⟨"U", .pub⟩, .pub "$B.2")]
def i4 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [10])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 14), (⟨"X", .pub⟩, .pub "$A")]
def i5 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"Ya", .fresh⟩, .fresh 21), (⟨"ltkA", .fresh⟩, .fresh 14), (⟨"ltkB", .fresh⟩, .fresh 4), (⟨"na", .fresh⟩, .fresh 19), (⟨"ta", .fresh⟩, .fresh 18), (⟨"xa", .fresh⟩, .fresh 20), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i6 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [7, 16])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 25), (⟨"X", .pub⟩, .pub "$A.1")]
def i7 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"Ya", .fresh⟩, .fresh 32), (⟨"ltkA", .fresh⟩, .fresh 25), (⟨"ltkB", .fresh⟩, .fresh 0), (⟨"na", .fresh⟩, .fresh 30), (⟨"ta", .fresh⟩, .fresh 29), (⟨"xa", .fresh⟩, .fresh 31), (⟨"A", .pub⟩, .pub "$A.1"), (⟨"B", .pub⟩, .pub "$X")]
def i8 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [3, 27])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 36), (⟨"X", .pub⟩, .pub "$A.2")]
def i9 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 40), (⟨"X", .pub⟩, .pub "$B.1")]
def i10 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"Ya", .fresh⟩, .fresh 47), (⟨"ltkA", .fresh⟩, .fresh 40), (⟨"ltkB", .fresh⟩, .fresh 8), (⟨"na", .fresh⟩, .fresh 45), (⟨"ta", .fresh⟩, .fresh 44), (⟨"xa", .fresh⟩, .fresh 46), (⟨"A", .pub⟩, .pub "$B.1"), (⟨"B", .pub⟩, .pub "$B.2")]
def i11 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [11, 42])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"Ya", .fresh⟩, .fresh 54), (⟨"ltkA", .fresh⟩, .fresh 36), (⟨"ltkB", .fresh⟩, .fresh 40), (⟨"na", .fresh⟩, .fresh 52), (⟨"ta", .fresh⟩, .fresh 51), (⟨"xa", .fresh⟩, .fresh 53), (⟨"A", .pub⟩, .pub "$A.2"), (⟨"B", .pub⟩, .pub "$B.1")]
def i12 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [43, 38])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"Ya", .fresh⟩, .fresh 61), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"ltkB", .fresh⟩, .fresh 40), (⟨"na", .fresh⟩, .fresh 59), (⟨"ta", .fresh⟩, .fresh 58), (⟨"xa", .fresh⟩, .fresh 60), (⟨"A", .pub⟩, .pub "$X"), (⟨"B", .pub⟩, .pub "$B.1")]
def i13 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [43, 2])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "pair" [.pub "$B.2", .app "pair" [.pub "?tb.2", .app "pair" [.app "h" [.app "pair" [.pub "$B.1", .app "pair" [.pub "?tb.1", .app "pair" [.app "h" [.app "pair" [.pub "?ta", .app "pair" [.pub "?na", .app "pair" [.pub "$B", .app "pair" [.pub "?xa", .app "aenc" [.fresh 21, .app "pk" [.fresh 4]]]]]]], .app "pair" [.pub "$X", .app "pair" [.fresh 59, .app "pair" [.pub "?xb.1", .app "aenc" [.fresh 32, .app "pk" [.fresh 0]]]]]]]]], .app "pair" [.pub "$B.1", .app "pair" [.fresh 45, .app "pair" [.pub "?xb.2", .app "pair" [.app "aenc" [.fresh 54, .app "pk" [.fresh 40]], .app "pair" [.app "h" [.app "pair" [.pub "$B.2", .app "pair" [.pub "?tb.2", .app "pair" [.app "h" [.app "pair" [.pub "$B.1", .app "pair" [.pub "?tb.1", .app "pair" [.app "h" [.app "pair" [.pub "?ta", .app "pair" [.pub "?na", .app "pair" [.pub "$B", .app "pair" [.pub "?xa", .app "aenc" [.fresh 21, .app "pk" [.fresh 4]]]]]]], .app "pair" [.pub "$X", .app "pair" [.fresh 59, .app "pair" [.pub "?xb.1", .app "aenc" [.fresh 32, .app "pk" [.fresh 0]]]]]]]]], .app "pair" [.pub "$B.1", .app "pair" [.fresh 45, .app "pair" [.pub "?xb.2", .app "aenc" [.fresh 54, .app "pk" [.fresh 40]]]]]]]]], .app "sign" [.app "h" [.app "pair" [.pub "$B.2", .app "pair" [.pub "?tb.2", .app "pair" [.app "h" [.app "pair" [.pub "$B.1", .app "pair" [.pub "?tb.1", .app "pair" [.app "h" [.app "pair" [.pub "?ta", .app "pair" [.pub "?na", .app "pair" [.pub "$B", .app "pair" [.pub "?xa", .app "aenc" [.fresh 21, .app "pk" [.fresh 4]]]]]]], .app "pair" [.pub "$X", .app "pair" [.fresh 59, .app "pair" [.pub "?xb.1", .app "aenc" [.fresh 32, .app "pk" [.fresh 0]]]]]]]]], .app "pair" [.pub "$B.1", .app "pair" [.fresh 45, .app "pair" [.pub "?xb.2", .app "aenc" [.fresh 54, .app "pk" [.fresh 40]]]]]]]]], .fresh 8]]]]]]]]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"Ya", .fresh⟩, .fresh 47), (⟨"ltkA", .fresh⟩, .fresh 40), (⟨"ltkB", .fresh⟩, .fresh 8), (⟨"na", .fresh⟩, .fresh 45), (⟨"ta", .fresh⟩, .fresh 44), (⟨"xa", .fresh⟩, .fresh 46), (⟨"Yb", .msg⟩, .fresh 54), (⟨"nb", .msg⟩, .app "h" [.app "pair" [.pub "$B.1", .app "pair" [.pub "?tb.1", .app "pair" [.app "h" [.app "pair" [.pub "?ta", .app "pair" [.pub "?na", .app "pair" [.pub "$B", .app "pair" [.pub "?xa", .app "aenc" [.fresh 21, .app "pk" [.fresh 4]]]]]]], .app "pair" [.pub "$X", .app "pair" [.fresh 59, .app "pair" [.pub "?xb.1", .app "aenc" [.fresh 32, .app "pk" [.fresh 0]]]]]]]]]), (⟨"tb", .msg⟩, .pub "?tb.2"), (⟨"xb", .msg⟩, .pub "?xb.2"), (⟨"A", .pub⟩, .pub "$B.1"), (⟨"B", .pub⟩, .pub "$B.2")]
def i15 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [11, 42, 49, 66])⟩
def s15 : ExecTrace := runStep transition s14 i15
def i16 : transition.Input := ⟨.isend, (.app "pair" [.pub "$B.1", .app "pair" [.pub "?tb.1", .app "pair" [.app "h" [.app "pair" [.pub "?ta", .app "pair" [.pub "?na", .app "pair" [.pub "$B", .app "pair" [.pub "?xa", .app "aenc" [.fresh 21, .app "pk" [.fresh 4]]]]]]], .app "pair" [.pub "$X", .app "pair" [.fresh 59, .app "pair" [.pub "?xb.1", .app "pair" [.app "aenc" [.fresh 32, .app "pk" [.fresh 0]], .app "pair" [.app "h" [.app "pair" [.pub "$B.1", .app "pair" [.pub "?tb.1", .app "pair" [.app "h" [.app "pair" [.pub "?ta", .app "pair" [.pub "?na", .app "pair" [.pub "$B", .app "pair" [.pub "?xa", .app "aenc" [.fresh 21, .app "pk" [.fresh 4]]]]]]], .app "pair" [.pub "$X", .app "pair" [.fresh 59, .app "pair" [.pub "?xb.1", .app "aenc" [.fresh 32, .app "pk" [.fresh 0]]]]]]]]], .app "sign" [.app "h" [.app "pair" [.pub "$B.1", .app "pair" [.pub "?tb.1", .app "pair" [.app "h" [.app "pair" [.pub "?ta", .app "pair" [.pub "?na", .app "pair" [.pub "$B", .app "pair" [.pub "?xa", .app "aenc" [.fresh 21, .app "pk" [.fresh 4]]]]]]], .app "pair" [.pub "$X", .app "pair" [.fresh 59, .app "pair" [.pub "?xb.1", .app "aenc" [.fresh 32, .app "pk" [.fresh 0]]]]]]]]], .fresh 40]]]]]]]]] : GTerm).eval sig⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"Ya", .fresh⟩, .fresh 61), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"ltkB", .fresh⟩, .fresh 40), (⟨"na", .fresh⟩, .fresh 59), (⟨"ta", .fresh⟩, .fresh 58), (⟨"xa", .fresh⟩, .fresh 60), (⟨"Yb", .msg⟩, .fresh 32), (⟨"nb", .msg⟩, .app "h" [.app "pair" [.pub "?ta", .app "pair" [.pub "?na", .app "pair" [.pub "$B", .app "pair" [.pub "?xa", .app "aenc" [.fresh 21, .app "pk" [.fresh 4]]]]]]]), (⟨"tb", .msg⟩, .pub "?tb.1"), (⟨"xb", .msg⟩, .pub "?xb.1"), (⟨"A", .pub⟩, .pub "$X"), (⟨"B", .pub⟩, .pub "$B.1")]
def i17 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [43, 2, 63, 70])⟩
def s17 : ExecTrace := runStep transition s16 i17
def i18 : transition.Input := ⟨.isend, (.app "pair" [.pub "$X", .app "pair" [.pub "?ta", .app "pair" [.pub "?na", .app "pair" [.pub "$B", .app "pair" [.pub "?xa", .app "pair" [.app "aenc" [.fresh 21, .app "pk" [.fresh 4]], .app "pair" [.app "h" [.app "pair" [.pub "?ta", .app "pair" [.pub "?na", .app "pair" [.pub "$B", .app "pair" [.pub "?xa", .app "aenc" [.fresh 21, .app "pk" [.fresh 4]]]]]]], .app "sign" [.app "h" [.app "pair" [.pub "?ta", .app "pair" [.pub "?na", .app "pair" [.pub "$B", .app "pair" [.pub "?xa", .app "aenc" [.fresh 21, .app "pk" [.fresh 4]]]]]]], .fresh 0]]]]]]]] : GTerm).eval sig⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"Yb", .fresh⟩, .fresh 78), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"ltkB", .fresh⟩, .fresh 4), (⟨"nb", .fresh⟩, .fresh 76), (⟨"tb", .fresh⟩, .fresh 75), (⟨"xb", .fresh⟩, .fresh 77), (⟨"Ya", .msg⟩, .fresh 21), (⟨"na", .msg⟩, .pub "?na"), (⟨"ta", .msg⟩, .pub "?ta"), (⟨"x", .msg⟩, .pub "$X"), (⟨"xa", .msg⟩, .pub "?xa"), (⟨"B", .pub⟩, .pub "$B")]
def i19 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [74, 3, 6])⟩
def s19 : ExecTrace := runStep transition s18 i19

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig CcittX509_3.Register_pk.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig CcittX509_3.Register_pk.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig CcittX509_3.Register_pk.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig CcittX509_3.Reveal_ltk.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig CcittX509_3.Register_pk.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig CcittX509_3.A_send_1.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig CcittX509_3.Register_pk.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig CcittX509_3.A_send_1.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig CcittX509_3.Register_pk.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig CcittX509_3.Register_pk.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig CcittX509_3.A_send_1.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig CcittX509_3.A_send_1.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig CcittX509_3.A_send_1.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.app "pair" [.pub "$B.2", .app "pair" [.pub "?tb.2", .app "pair" [.app "h" [.app "pair" [.pub "$B.1", .app "pair" [.pub "?tb.1", .app "pair" [.app "h" [.app "pair" [.pub "?ta", .app "pair" [.pub "?na", .app "pair" [.pub "$B", .app "pair" [.pub "?xa", .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 24]]]]]]]]]]], .app "pair" [.pub "$X", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 64]]], .app "pair" [.pub "?xb.1", .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 35]]]]]]]]]]]]], .app "pair" [.pub "$B.1", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 50]]], .app "pair" [.pub "?xb.2", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 57]]]]]], .app "pair" [.app "h" [.app "pair" [.pub "$B.2", .app "pair" [.pub "?tb.2", .app "pair" [.app "h" [.app "pair" [.pub "$B.1", .app "pair" [.pub "?tb.1", .app "pair" [.app "h" [.app "pair" [.pub "?ta", .app "pair" [.pub "?na", .app "pair" [.pub "$B", .app "pair" [.pub "?xa", .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 24]]]]]]]]]]], .app "pair" [.pub "$X", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 64]]], .app "pair" [.pub "?xb.1", .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 35]]]]]]]]]]]]], .app "pair" [.pub "$B.1", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 50]]], .app "pair" [.pub "?xb.2", .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 57]]]]]]]]]]]]], .app "sign" [.app "h" [.app "pair" [.pub "$B.2", .app "pair" [.pub "?tb.2", .app "pair" [.app "h" [.app "pair" [.pub "$B.1", .app "pair" [.pub "?tb.1", .app "pair" [.app "h" [.app "pair" [.pub "?ta", .app "pair" [.pub "?na", .app "pair" [.pub "$B", .app "pair" [.pub "?xa", .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 24]]]]]]]]]]], .app "pair" [.pub "$X", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 64]]], .app "pair" [.pub "?xb.1", .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 35]]]]]]]]]]]]], .app "pair" [.pub "$B.1", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 50]]], .app "pair" [.pub "?xb.2", .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 57]]]]]]]]]]]]], .sent 13]]]]]]]]]) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig CcittX509_3.A_send_2.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (Deriv.sound sig s15 (.app "pair" [.pub "$B.1", .app "pair" [.pub "?tb.1", .app "pair" [.app "h" [.app "pair" [.pub "?ta", .app "pair" [.pub "?na", .app "pair" [.pub "$B", .app "pair" [.pub "?xa", .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 24]]]]]]]]]]], .app "pair" [.pub "$X", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 64]]], .app "pair" [.pub "?xb.1", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 35]]]]]], .app "pair" [.app "h" [.app "pair" [.pub "$B.1", .app "pair" [.pub "?tb.1", .app "pair" [.app "h" [.app "pair" [.pub "?ta", .app "pair" [.pub "?na", .app "pair" [.pub "$B", .app "pair" [.pub "?xa", .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 24]]]]]]]]]]], .app "pair" [.pub "$X", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.sent 64]]], .app "pair" [.pub "?xb.1", .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 35]]]]]]]]]]]]], .app "snd" [.app "snd" [.sent 68]]]]]]]]]]) _ (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig CcittX509_3.A_send_2.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (Deriv.sound sig s17 (.app "pair" [.pub "$X", .app "pair" [.pub "?ta", .app "pair" [.pub "?na", .app "pair" [.pub "$B", .app "pair" [.pub "?xa", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 24]]]]]], .app "pair" [.app "h" [.app "pair" [.pub "?ta", .app "pair" [.pub "?na", .app "pair" [.pub "$B", .app "pair" [.pub "?xa", .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.sent 24]]]]]]]]]]], .app "snd" [.app "snd" [.sent 72]]]]]]]]]) _ (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig CcittX509_3.B_receive_1.deep bs19 (by native_decide) (by native_decide))

theorem reachable : s19.Reachable transition := r19

theorem linear : Linear TamarinDyLean.DFact s19 := linear_of_nodup s19 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s19).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s19 CcittX509_3.agreement_B.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s19))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s19 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ CcittX509_3.agreement_B := fun h => TamarinDyLean.ev_false (actionAt_iff s19) (by native_decide) (((semantics_iff CcittX509_3.agreement_B.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s19 reachable linear restrictions_hold)
end CcittX509_3.Replay
