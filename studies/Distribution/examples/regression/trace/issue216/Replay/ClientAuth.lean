-- The replay of Tamarin's trace for lemma `ClientAuth` of `examples/regression/trace/issue216.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.regression.trace.issue216.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.regression.trace.issue216.ReplayModel

set_option tamarin.corpusLemmas true

namespace CTA.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 0), (⟨"y", .fresh⟩, .fresh 1), (⟨"Auth", .pub⟩, .pub "$Auth"), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"Sibling", .pub⟩, .pub "$Sibling")]
def i1 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 6), (⟨"y", .fresh⟩, .fresh 7), (⟨"Auth", .pub⟩, .pub "$Auth"), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"Sibling", .pub⟩, .pub "$Sibling")]
def i2 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"pk", .msg⟩, .app "pk" [.app "plus" [.fresh 6, .fresh 7]]), (⟨"Auth", .pub⟩, .pub "$Auth"), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"Sibling", .pub⟩, .pub "$Sibling")]
def i3 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [11])⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 14), (⟨"y", .fresh⟩, .fresh 15), (⟨"Auth", .pub⟩, .pub "$Auth"), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"Sibling", .pub⟩, .pub "$Sibling")]
def i4 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [])⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"x", .fresh⟩, .fresh 20), (⟨"y", .fresh⟩, .fresh 21), (⟨"Auth", .pub⟩, .pub "$Auth.1"), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"Sibling", .pub⟩, .pub "$Sibling")]
def i5 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"pk", .msg⟩, .app "pk" [.app "plus" [.fresh 14, .fresh 15]]), (⟨"Auth", .pub⟩, .pub "$Auth"), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"Sibling", .pub⟩, .pub "$Sibling")]
def i6 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [19])⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.app "pk" [.app "plus" [.fresh 14, .fresh 15]] : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"n", .fresh⟩, .fresh 30), (⟨"pk", .msg⟩, .app "pk" [.app "plus" [.fresh 14, .fresh 15]]), (⟨"Auth", .pub⟩, .pub "$Auth"), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"Sibling", .pub⟩, .pub "$Sibling")]
def i8 : transition.Input := ⟨.rule ⟨6, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [29, 19])⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "enc" [.fresh 30, .app "pk" [.app "plus" [.fresh 14, .fresh 15]]] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "enc" [.fresh 30, .app "pk" [.app "plus" [.fresh 14, .fresh 15]]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def i11 : transition.Input := ⟨.isend, (.app "enc" [.fresh 30, .app "pk" [.app "plus" [.fresh 14, .fresh 15]]] : GTerm).eval sig⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.app "enc" [.fresh 30, .app "pk" [.app "plus" [.fresh 14, .fresh 15]]] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def i13 : transition.Input := ⟨.isend, (.app "enc" [.fresh 30, .app "pk" [.app "plus" [.fresh 14, .fresh 15]]] : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"n", .fresh⟩, .fresh 30), (⟨"pk", .msg⟩, .app "pk" [.app "plus" [.fresh 14, .fresh 15]]), (⟨"y", .msg⟩, .fresh 21), (⟨"Auth", .pub⟩, .pub "$Auth"), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"Sibling", .pub⟩, .pub "$Sibling")]
def i14 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [43, 24, 19])⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"n", .fresh⟩, .fresh 30), (⟨"pk", .msg⟩, .app "pk" [.app "plus" [.fresh 14, .fresh 15]]), (⟨"y", .msg⟩, .fresh 15), (⟨"Auth", .pub⟩, .pub "$Auth"), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"Sibling", .pub⟩, .pub "$Sibling")]
def i15 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [35, 18, 19])⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"n", .fresh⟩, .fresh 30), (⟨"pk", .msg⟩, .app "pk" [.app "plus" [.fresh 14, .fresh 15]]), (⟨"Auth", .pub⟩, .pub "$Auth"), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"Sibling", .pub⟩, .pub "$Sibling")]
def i16 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [37, 19])⟩
def s16 : ExecTrace := runStep transition s15 i16
def bs17 : TamarinDyLean.Replay.Bindings := [(⟨"n", .fresh⟩, .fresh 30), (⟨"pk", .msg⟩, .app "pk" [.app "plus" [.fresh 14, .fresh 15]]), (⟨"x", .msg⟩, .fresh 14), (⟨"y", .msg⟩, .fresh 15), (⟨"Auth", .pub⟩, .pub "$Auth"), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"Sibling", .pub⟩, .pub "$Sibling")]
def i17 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs17, [47, 49, 17, 19])⟩
def s17 : ExecTrace := runStep transition s16 i17
def bs18 : TamarinDyLean.Replay.Bindings := [(⟨"n", .fresh⟩, .fresh 30), (⟨"pk", .msg⟩, .app "pk" [.app "plus" [.fresh 14, .fresh 15]]), (⟨"y", .msg⟩, .fresh 15), (⟨"Auth", .pub⟩, .pub "$Auth"), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"Sibling", .pub⟩, .pub "$Sibling")]
def i18 : transition.Input := ⟨.rule ⟨8, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs18, [39, 18, 19])⟩
def s18 : ExecTrace := runStep transition s17 i18
def bs19 : TamarinDyLean.Replay.Bindings := [(⟨"n", .fresh⟩, .fresh 30), (⟨"pk", .msg⟩, .app "pk" [.app "plus" [.fresh 14, .fresh 15]]), (⟨"Auth", .pub⟩, .pub "$Auth"), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"Sibling", .pub⟩, .pub "$Sibling")]
def i19 : transition.Input := ⟨.rule ⟨7, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs19, [41, 19])⟩
def s19 : ExecTrace := runStep transition s18 i19
def bs20 : TamarinDyLean.Replay.Bindings := [(⟨"n", .fresh⟩, .fresh 30), (⟨"pk", .msg⟩, .app "pk" [.app "plus" [.fresh 14, .fresh 15]]), (⟨"x", .msg⟩, .fresh 14), (⟨"y", .msg⟩, .fresh 15), (⟨"Auth", .pub⟩, .pub "$Auth"), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"Sibling", .pub⟩, .pub "$Sibling")]
def i20 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs20, [54, 56, 17, 19])⟩
def s20 : ExecTrace := runStep transition s19 i20
def i21 : transition.Input := ⟨.isend, (.fresh 30 : GTerm).eval sig⟩
def s21 : ExecTrace := runStep transition s20 i21
def bs22 : TamarinDyLean.Replay.Bindings := [(⟨"n", .msg⟩, .fresh 30), (⟨"pk", .msg⟩, .app "pk" [.app "plus" [.fresh 14, .fresh 15]]), (⟨"Auth", .pub⟩, .pub "$Auth"), (⟨"Server", .pub⟩, .pub "$Server"), (⟨"Sibling", .pub⟩, .pub "$Sibling")]
def i22 : transition.Input := ⟨.rule ⟨10, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs22, [61, 32, 19])⟩
def s22 : ExecTrace := runStep transition s21 i22

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig CTA.Register.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig CTA.Register.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig CTA.Client_1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig CTA.Register.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig CTA.Register.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig CTA.Client_1.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.sent 27) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig CTA.Server_1.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.sent 33) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.sent 33) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (Deriv.sound sig s10 (.sent 33) _ (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.sent 33) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.sent 33) _ (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig CTA.Sibling_1.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig CTA.Sibling_1.deep bs15 (by native_decide) (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig CTA.Authenticator_1.deep bs16 (by native_decide) (by native_decide))
theorem r17 : s17.Reachable transition := reachable_step r16 i17 (TamarinDyLean.Replay.wf sig CTA.Authenticator_2.deep bs17 (by native_decide) (by native_decide))
theorem r18 : s18.Reachable transition := reachable_step r17 i18 (TamarinDyLean.Replay.wf sig CTA.Sibling_1.deep bs18 (by native_decide) (by native_decide))
theorem r19 : s19.Reachable transition := reachable_step r18 i19 (TamarinDyLean.Replay.wf sig CTA.Authenticator_1.deep bs19 (by native_decide) (by native_decide))
theorem r20 : s20.Reachable transition := reachable_step r19 i20 (TamarinDyLean.Replay.wf sig CTA.Authenticator_2.deep bs20 (by native_decide) (by native_decide))
theorem r21 : s21.Reachable transition := reachable_step r20 i21 (Deriv.sound sig s20 (.sent 59) _ (by native_decide))
theorem r22 : s22.Reachable transition := reachable_step r21 i22 (TamarinDyLean.Replay.wf sig CTA.Server_2.deep bs22 (by native_decide) (by native_decide))

theorem reachable : s22.Reachable transition := r22

theorem linear : Linear TamarinDyLean.DFact s22 := linear_of_nodup s22 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s22).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s22 CTA.ClientAuth.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s22))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s22 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : CTA.ClientAuth := (semantics_iff CTA.ClientAuth.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s22, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s22) (by native_decide)⟩
end CTA.Replay
