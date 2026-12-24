-- The replay of Tamarin's trace for lemma `exists_detect_no_I_compromise` of `examples/csf17/iso-iec9798-modified.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.csf17.iso_iec9798_modified.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.csf17.iso_iec9798_modified.ReplayModel

set_option tamarin.corpusLemmas true

namespace ISO_IEC9798_3_3_Modified.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 4)]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 0)]
def i3 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [2])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 10)]
def i4 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 14)]
def i5 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 18), (⟨"ltkA", .fresh⟩, .fresh 10), (⟨"ltkB", .fresh⟩, .fresh 14)]
def i6 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [12, 16])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 18), (⟨"ltkA", .fresh⟩, .fresh 10), (⟨"ni", .fresh⟩, .fresh 21), (⟨"commit", .msg⟩, .app "sign" [.pub "uninitialized", .pub "notoken"]), (⟨"commitmsg", .msg⟩, .pub "uninitialized"), (⟨"pkB", .msg⟩, .app "pk" [.fresh 14])]
def i7 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [20])⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 25)]
def i8 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [])⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"ltkA", .fresh⟩, .fresh 29)]
def i9 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [])⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 33), (⟨"ltkA", .fresh⟩, .fresh 10), (⟨"ltkB", .fresh⟩, .fresh 29)]
def i10 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [12, 31])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 33), (⟨"ltkA", .fresh⟩, .fresh 10), (⟨"ni", .fresh⟩, .fresh 36), (⟨"commit", .msg⟩, .app "sign" [.pub "uninitialized", .pub "notoken"]), (⟨"commitmsg", .msg⟩, .pub "uninitialized"), (⟨"pkB", .msg⟩, .app "pk" [.fresh 29])]
def i11 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [35])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 40), (⟨"ltkA", .fresh⟩, .fresh 29), (⟨"ltkB", .fresh⟩, .fresh 25)]
def i12 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [31, 27])⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 40), (⟨"ltkA", .fresh⟩, .fresh 29), (⟨"ni", .fresh⟩, .fresh 43), (⟨"commit", .msg⟩, .app "sign" [.pub "uninitialized", .pub "notoken"]), (⟨"commitmsg", .msg⟩, .pub "uninitialized"), (⟨"pkB", .msg⟩, .app "pk" [.fresh 25])]
def i13 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [42])⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"ltk", .fresh⟩, .fresh 29)]
def i14 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [31])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 49), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"ltkB", .fresh⟩, .fresh 4)]
def i15 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [2, 6])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 49), (⟨"ltkA", .fresh⟩, .fresh 0), (⟨"ni", .fresh⟩, .fresh 52), (⟨"commit", .msg⟩, .app "sign" [.pub "uninitialized", .pub "notoken"]), (⟨"commitmsg", .msg⟩, .pub "uninitialized"), (⟨"pkB", .msg⟩, .app "pk" [.fresh 4])]
def i16 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [51])⟩
def s16 : ExecTrace := runStep transition s15 i16
def i17 : transition.Input := ⟨.isend, (.app "pair" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 29], .app "pair" [.app "pk" [.fresh 10], .app "pair" [.pub "?nr", .app "pair" [.fresh 36, .app "pair" [.app "pk" [.fresh 0], .app "pair" [.pub "?newcommit", .app "sign" [.app "pair" [.fresh 36, .app "pair" [.app "sign" [.pub "uninitialized", .pub "notoken"], .app "pair" [.pub "?nr", .pub "?newcommit"]]], .fresh 0]]]]]]]], .app "sign" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 29], .app "pair" [.app "pk" [.fresh 10], .app "pair" [.pub "?nr", .app "pair" [.fresh 36, .app "pair" [.app "pk" [.fresh 0], .app "pair" [.pub "?newcommit", .app "sign" [.app "pair" [.fresh 36, .app "pair" [.app "sign" [.pub "uninitialized", .pub "notoken"], .app "pair" [.pub "?nr", .pub "?newcommit"]]], .fresh 0]]]]]]]], .fresh 29]] : GTerm).eval sig⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"id", .fresh⟩, .fresh 33), (⟨"ltkA", .fresh⟩, .fresh 10), (⟨"commit", .msg⟩, .app "sign" [.pub "uninitialized", .pub "notoken"]), (⟨"commitmsg", .msg⟩, .pub "uninitialized"), (⟨"nccsig", .msg⟩, .app "sign" [.app "pair" [.fresh 36, .app "pair" [.app "sign" [.pub "uninitialized", .pub "notoken"], .app "pair" [.pub "?nr", .pub "?newcommit"]]], .fresh 0]), (⟨"newcommit", .msg⟩, .pub "?newcommit"), (⟨"ni", .msg⟩, .fresh 36), (⟨"nr", .msg⟩, .pub "?nr"), (⟨"pkB", .msg⟩, .app "pk" [.fresh 29]), (⟨"proof", .msg⟩, .app "pk" [.fresh 0]), (⟨"sig", .msg⟩, .app "sign" [.app "pair" [.pub "2", .app "pair" [.app "pk" [.fresh 29], .app "pair" [.app "pk" [.fresh 10], .app "pair" [.pub "?nr", .app "pair" [.fresh 36, .app "pair" [.app "pk" [.fresh 0], .app "pair" [.pub "?newcommit", .app "sign" [.app "pair" [.fresh 36, .app "pair" [.app "sign" [.pub "uninitialized", .pub "notoken"], .app "pair" [.pub "?nr", .pub "?newcommit"]]], .fresh 0]]]]]]]], .fresh 29])]
def i18 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [38, 57])⟩
def s18 : ExecTrace := runStep transition s17 i18

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig ISO_IEC9798_3_3_Modified.RegisterKey.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig ISO_IEC9798_3_3_Modified.RegisterKey.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig ISO_IEC9798_3_3_Modified.CompromiseKey.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig ISO_IEC9798_3_3_Modified.RegisterKey.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig ISO_IEC9798_3_3_Modified.RegisterKey.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig ISO_IEC9798_3_3_Modified.BindState_Init.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (TamarinDyLean.Replay.wf sig ISO_IEC9798_3_3_Modified.I_1.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig ISO_IEC9798_3_3_Modified.RegisterKey.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig ISO_IEC9798_3_3_Modified.RegisterKey.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig ISO_IEC9798_3_3_Modified.BindState_Init.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig ISO_IEC9798_3_3_Modified.I_1.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig ISO_IEC9798_3_3_Modified.BindState_Init.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig ISO_IEC9798_3_3_Modified.I_1.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig ISO_IEC9798_3_3_Modified.CompromiseKey.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig ISO_IEC9798_3_3_Modified.BindState_Init.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig ISO_IEC9798_3_3_Modified.I_1.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (Deriv.sound sig s16 (.app "pair" [.app "pair" [.pub "2", .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 46]]], .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 24]]], .app "pair" [.pub "?nr", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 39]]]]], .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 55]]], .app "pair" [.pub "?newcommit", .app "sign" [.app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 39]]]]], .app "pair" [.app "sign" [.pub "uninitialized", .pub "notoken"], .app "pair" [.pub "?nr", .pub "?newcommit"]]], .sent 9]]]]]]]], .app "sign" [.app "pair" [.pub "2", .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 46]]], .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 24]]], .app "pair" [.pub "?nr", .app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 39]]]]], .app "pair" [.app "fst" [.app "snd" [.app "fst" [.sent 55]]], .app "pair" [.pub "?newcommit", .app "sign" [.app "pair" [.app "fst" [.app "snd" [.app "snd" [.app "snd" [.app "fst" [.sent 39]]]]], .app "pair" [.app "sign" [.pub "uninitialized", .pub "notoken"], .app "pair" [.pub "?nr", .pub "?newcommit"]]], .sent 9]]]]]]]], .sent 48]]) _ (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig ISO_IEC9798_3_3_Modified.I_2_detect.deep bs18 (by native_decide) (by native_decide))

theorem reachable : s18.Reachable transition := r18

theorem linear : Linear TamarinDyLean.DFact s18 := linear_of_nodup s18 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s18).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s18 ISO_IEC9798_3_3_Modified.exists_detect_no_I_compromise.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s18))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s18 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : ISO_IEC9798_3_3_Modified.exists_detect_no_I_compromise := (semantics_iff ISO_IEC9798_3_3_Modified.exists_detect_no_I_compromise.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s18, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s18) (by native_decide)⟩
end ISO_IEC9798_3_3_Modified.Replay
