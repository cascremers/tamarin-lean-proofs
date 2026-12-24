import Distribution.examples.csf26_ac.jcs19_xor_UD.OTYT06.Csf26OTYT06
import TamarinDyLean.Replay.Semantics

set_option tamarin.corpusLemmas true

#tamarin_dylean OTYT06.deep as OTYT06.Attack
namespace OTYT06.Attack
open DY Tamarin
set_option maxRecDepth 8192

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 0)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.pub "a" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 0), (⟨"r1", .msg⟩, .pub "a"), (⟨"x", .msg⟩, .fresh 0)]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [5, 3])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.pub "b" : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 0), (⟨"newkey", .msg⟩, .pub "b"), (⟨"x", .msg⟩, .fresh 0)]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [11, 7, 8])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 0), (⟨"x", .msg⟩, .fresh 0), (⟨"y", .msg⟩, .app "xorr" [.fresh 0, .pub "b"])]
def i6 : transition.Input := ⟨.rule ⟨5, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [2, 13])⟩
def s6 : ExecTrace := runStep transition s5 i6
def bs7 : TamarinDyLean.Replay.Bindings := [(⟨"r1", .fresh⟩, .fresh 4)]
def i7 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs7, [])⟩
def s7 : ExecTrace := runStep transition s1 i7
def i8 : transition.Input := ⟨.isend, (.fresh 4 : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 0), (⟨"r1", .msg⟩, .fresh 4), (⟨"x", .msg⟩, .fresh 0)]
def i9 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [9, 3])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "h" [.app "xorr" [.fresh 0, .fresh 4]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 0), (⟨"k1", .fresh⟩, .fresh 16), (⟨"kp", .fresh⟩, .fresh 0), (⟨"r1", .fresh⟩, .fresh 4), (⟨"xoredhash", .msg⟩, .app "h" [.app "xorr" [.fresh 0, .fresh 4]])]
def i11 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [6, 2, 15])⟩
def s11 : ExecTrace := runStep transition s10 i11
def bs12 : TamarinDyLean.Replay.Bindings := [(⟨"r1", .fresh⟩, .fresh 20)]
def i12 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs12, [])⟩
def s12 : ExecTrace := runStep transition s11 i12
def i13 : transition.Input := ⟨.isend, (.app "xorr" [.fresh 0, .app "xorr" [.fresh 16, .fresh 20]] : GTerm).eval sig⟩
def s13 : ExecTrace := runStep transition s12 i13
def bs14 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 0), (⟨"r1", .msg⟩, .app "xorr" [.fresh 0, .app "xorr" [.fresh 16, .fresh 20]]), (⟨"x", .msg⟩, .fresh 0)]
def i14 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs14, [25, 11])⟩
def s14 : ExecTrace := runStep transition s13 i14
def i15 : transition.Input := ⟨.isend, (.app "h" [.app "xorr" [.fresh 16, .fresh 20]] : GTerm).eval sig⟩
def s15 : ExecTrace := runStep transition s14 i15
def bs16 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 0), (⟨"k1", .fresh⟩, .fresh 32), (⟨"kp", .fresh⟩, .fresh 16), (⟨"r1", .fresh⟩, .fresh 20), (⟨"xoredhash", .msg⟩, .app "h" [.app "xorr" [.fresh 16, .fresh 20]])]
def i16 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs16, [22, 18, 31])⟩
def s16 : ExecTrace := runStep transition s15 i16
theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Setup.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "a") _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig tag1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.pub "b") _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig tag2.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (TamarinDyLean.Replay.wf sig desynchronized.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r1 i7 (TamarinDyLean.Replay.wf sig reader1.deep bs7 (by native_decide) (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.sent 7) _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig tag1.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.sent 13) _ (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig reader2.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (TamarinDyLean.Replay.wf sig reader1.deep bs12 (by native_decide) (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (Deriv.sound sig s12 (.app "xorr" [.sent 23, .sent 19]) _ (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (TamarinDyLean.Replay.wf sig tag1.deep bs14 (by native_decide) (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (Deriv.sound sig s14 (.sent 29) _ (by native_decide))
theorem r16 : s16.Reachable transition := reachable_step r15 i16 (TamarinDyLean.Replay.wf sig reader2.deep bs16 (by native_decide) (by native_decide))

#tamarin_model_correspondence

theorem linear5 : Linear TamarinDyLean.DFact s5 := linear_of_nodup s5 (by native_decide)
theorem restrictions5 : theoryData.restrictionsHold s5 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem alive_reader_refutation : ¬ alive_reader := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s5) (by native_decide)
    (((semantics_iff alive_reader.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s5 r5 linear5 restrictions5)

theorem linear6 : Linear TamarinDyLean.DFact s6 := linear_of_nodup s6 (by native_decide)
theorem restrictions6 : theoryData.restrictionsHold s6 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem desynch_impossible_refutation : ¬ desynch_impossible := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s6) (by native_decide)
    (((semantics_iff desynch_impossible.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s6 r6 linear6 restrictions6)

theorem linear16 : Linear TamarinDyLean.DFact s16 := linear_of_nodup s16 (by native_decide)
theorem restrictions16 : theoryData.restrictionsHold s16 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem WA_tag_refutation : ¬ WA_tag := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s16) (by native_decide)
    (((semantics_iff WA_tag.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s16 r16 linear16 restrictions16)

end OTYT06.Attack
