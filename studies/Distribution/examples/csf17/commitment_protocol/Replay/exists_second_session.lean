-- The replay of Tamarin's trace for lemma `exists_second_session` of `examples/csf17/commitment-protocol.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.csf17.commitment_protocol.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.csf17.commitment_protocol.ReplayModel

set_option tamarin.corpusLemmas true

namespace commitment_example.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 4)]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 8), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"ltkB", .fresh⟩, .fresh 4)]
def i3 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [2, 6])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 11), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"ltkB", .fresh⟩, .fresh 4)]
def i4 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [2, 6])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 11), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"ni", .fresh⟩, .fresh 14), (⟨"commit", .msg⟩, .app "sign" [.pub "uninitialized", .pub "notoken"]), (⟨"commitmsg", .msg⟩, .pub "uninitialized"), (⟨"pkB", .msg⟩, .app "pk" [.fresh 4])]
def i5 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [13])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 18)]
def i6 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 22), (⟨"ltkA", .fresh⟩, .fresh 4), (⟨"ltkB", .fresh⟩, .fresh 18)]
def i7 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [6, 20])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 22), (⟨"ltkA", .fresh⟩, .fresh 4), (⟨"ni", .fresh⟩, .fresh 25), (⟨"commit", .msg⟩, .app "sign" [.pub "uninitialized", .pub "notoken"]), (⟨"commitmsg", .msg⟩, .pub "uninitialized"), (⟨"pkB", .msg⟩, .app "pk" [.fresh 18])]
def i8 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [24])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 29)]
def i9 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 33), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"ltkB", .fresh⟩, .fresh 29)]
def i10 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [2, 31])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 33), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"ni", .fresh⟩, .fresh 36), (⟨"commit", .msg⟩, .app "sign" [.pub "uninitialized", .pub "notoken"]), (⟨"commitmsg", .msg⟩, .pub "uninitialized"), (⟨"pkB", .msg⟩, .app "pk" [.fresh 29])]
def i11 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [35])⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.fresh 14, .app "sign" [.pub "uninitialized", .pub "notoken"]]]]], .app "sign" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.fresh 14, .app "sign" [.pub "uninitialized", .pub "notoken"]]]]], .fresh 0]] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 8), (⟨"ltkB", .fresh⟩, .fresh 4), (⟨"newtok", .fresh⟩, .fresh 42), (⟨"commit", .msg⟩, .app "sign" [.pub "uninitialized", .pub "notoken"]), (⟨"icommit", .msg⟩, .app "sign" [.pub "uninitialized", .pub "notoken"]), (⟨"ni", .msg⟩, .fresh 14), (⟨"pkA", .msg⟩, .app "pk" [.fresh 0]), (⟨"sig", .msg⟩, .app "sign" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.fresh 14, .app "sign" [.pub "uninitialized", .pub "notoken"]]]]], .fresh 0]), (⟨"token", .msg⟩, .pub "notoken")]
def i13 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [10, 41])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.pub "notoken"], .app "pair" [.app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 14]]], .fresh 42], .app "sign" [.app "pair" [.fresh 14, .app "pair" [.app "sign" [.pub "uninitialized", .pub "notoken"], .app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 14]]], .fresh 42]]], .pub "notoken"]]]]]], .app "sign" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.pub "notoken"], .app "pair" [.app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 14]]], .fresh 42], .app "sign" [.app "pair" [.fresh 14, .app "pair" [.app "sign" [.pub "uninitialized", .pub "notoken"], .app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 14]]], .fresh 42]]], .pub "notoken"]]]]]], .fresh 4]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 11), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"commit", .msg⟩, .app "sign" [.pub "uninitialized", .pub "notoken"]), (⟨"commitmsg", .msg⟩, .pub "uninitialized"), (⟨"nccsig", .msg⟩, .app "sign" [.app "pair" [.fresh 14, .app "pair" [.app "sign" [.pub "uninitialized", .pub "notoken"], .app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 14]]], .fresh 42]]], .pub "notoken"]), (⟨"newcommit", .msg⟩, .app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 14]]], .fresh 42]), (⟨"ni", .msg⟩, .fresh 14), (⟨"pkB", .msg⟩, .app "pk" [.fresh 4]), (⟨"proof", .msg⟩, .app "pk" [.pub "notoken"]), (⟨"sig", .msg⟩, .app "sign" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.pub "notoken"], .app "pair" [.app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 14]]], .fresh 42], .app "sign" [.app "pair" [.fresh 14, .app "pair" [.app "sign" [.pub "uninitialized", .pub "notoken"], .app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 14]]], .fresh 42]]], .pub "notoken"]]]]]], .fresh 4])]
def i15 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [16, 48])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 11), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"ni", .fresh⟩, .fresh 51), (⟨"commit", .msg⟩, .app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 14]]], .fresh 42]), (⟨"commitmsg", .msg⟩, .app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 14]]]), (⟨"pkB", .msg⟩, .app "pk" [.fresh 4])]
def i16 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [50])⟩
def s16 : ExecTrace := runStep transition s15 i16
def i17 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.fresh 51, .app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 14]]], .fresh 42]]]]], .app "sign" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.fresh 51, .app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 14]]], .fresh 42]]]]], .fresh 0]] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 8), (⟨"ltkB", .fresh⟩, .fresh 4), (⟨"newtok", .fresh⟩, .fresh 57), (⟨"commit", .msg⟩, .app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 14]]], .fresh 42]), (⟨"icommit", .msg⟩, .app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 14]]], .fresh 42]), (⟨"ni", .msg⟩, .fresh 51), (⟨"pkA", .msg⟩, .app "pk" [.fresh 0]), (⟨"sig", .msg⟩, .app "sign" [.app "pair" [.pub "1", .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 4], .app "pair" [.fresh 51, .app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 14]]], .fresh 42]]]]], .fresh 0]), (⟨"token", .msg⟩, .fresh 42)]
def i18 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [44, 56])⟩
def s18 : ExecTrace := runStep transition s17 i18
def i19 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 42], .app "pair" [.app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 51]]], .fresh 57], .app "sign" [.app "pair" [.fresh 51, .app "pair" [.app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 14]]], .fresh 42], .app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 51]]], .fresh 57]]], .fresh 42]]]]]], .app "sign" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 42], .app "pair" [.app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 51]]], .fresh 57], .app "sign" [.app "pair" [.fresh 51, .app "pair" [.app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 14]]], .fresh 42], .app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 51]]], .fresh 57]]], .fresh 42]]]]]], .fresh 4]] : GTerm).eval sig⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 11), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"commit", .msg⟩, .app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 14]]], .fresh 42]), (⟨"commitmsg", .msg⟩, .app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 14]]]), (⟨"nccsig", .msg⟩, .app "sign" [.app "pair" [.fresh 51, .app "pair" [.app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 14]]], .fresh 42], .app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 51]]], .fresh 57]]], .fresh 42]), (⟨"newcommit", .msg⟩, .app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 51]]], .fresh 57]), (⟨"ni", .msg⟩, .fresh 51), (⟨"pkB", .msg⟩, .app "pk" [.fresh 4]), (⟨"proof", .msg⟩, .app "pk" [.fresh 42]), (⟨"sig", .msg⟩, .app "sign" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .app "pair" [.app "pk" [.fresh 42], .app "pair" [.app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 51]]], .fresh 57], .app "sign" [.app "pair" [.fresh 51, .app "pair" [.app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 14]]], .fresh 42], .app "sign" [.app "pair" [.pub "commit", .app "pair" [.app "pk" [.fresh 4], .app "pair" [.app "pk" [.fresh 0], .fresh 51]]], .fresh 57]]], .fresh 42]]]]]], .fresh 4])]
def i20 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [53, 63])⟩
def s20 : ExecTrace := runStep transition s19 i20

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig commitment_example.RegisterKey.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig commitment_example.RegisterKey.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig commitment_example.BindState_Resp.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig commitment_example.BindState_Init.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig commitment_example.I_1.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig commitment_example.RegisterKey.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig commitment_example.BindState_Init.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig commitment_example.I_1.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig commitment_example.RegisterKey.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig commitment_example.BindState_Init.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig commitment_example.I_1.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 39]]], .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 28]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 17]]]]], .app "sign" [.pub "uninitialized", .pub "notoken"]]]]], .app "snd" [.sent 17]]) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig commitment_example.R_2.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.app "pair" [.app "pair" [.pub "2", .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 28]]], .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 39]]], .app "pair" [.app "pk" [.pub "notoken"], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 46]]]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 46]]]]]]]]]]], .app "snd" [.sent 46]]) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig commitment_example.I_completed.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig commitment_example.I_1.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.app "pair" [.app "pair" [.pub "1", .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 39]]], .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 28]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 54]]]]], .app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 46]]]]]]]]]], .app "snd" [.sent 54]]) _ (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig commitment_example.R_2.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (Deriv.sound sig s18 (.app "pair" [.app "pair" [.pub "2", .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 28]]], .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 39]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 61]]]]], .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 61]]]]]], .app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 61]]]]]]]]]]], .app "snd" [.sent 61]]) _ (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig commitment_example.I_completed.deep bs20 (by native_decide) (by native_decide))

theorem reachable : s20.Reachable transition := r20

theorem linear : Linear TamarinDyLean.DFact s20 := linear_of_nodup s20 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s20).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s20 commitment_example.exists_second_session.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s20))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s20 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : commitment_example.exists_second_session := (semantics_iff commitment_example.exists_second_session.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s20, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s20) (by native_decide)⟩
end commitment_example.Replay
