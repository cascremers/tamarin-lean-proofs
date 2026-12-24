import Distribution.examples.csf26_ac.jcs19_xor_UD.LD07.Csf26LD07
import TamarinDyLean.Replay.Semantics

set_option tamarin.corpusLemmas true

#tamarin_dylean LD07.deep as LD07.Attack
namespace LD07.Attack
open DY Tamarin
set_option maxRecDepth 8192

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"k0", .fresh⟩, .fresh 0), (⟨"k1", .fresh⟩, .fresh 1)]
def i1 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.pub "a" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 0), (⟨"r1", .msg⟩, .pub "a"), (⟨"x", .msg⟩, .app "xorr" [.fresh 0, .fresh 1])]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [6, 4])⟩
def s3 : ExecTrace := runStep transition s2 i3
def i4 : transition.Input := ⟨.isend, (.app "pair" [.pub "a", .app "h" [.app "xorr" [.fresh 0, .app "xorr" [.fresh 1, .pub "a"]]]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
def bs5 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 0), (⟨"newhash", .msg⟩, .app "h" [.app "xorr" [.fresh 0, .app "xorr" [.fresh 1, .pub "a"]]]), (⟨"newkey", .msg⟩, .pub "a"), (⟨"x", .msg⟩, .app "xorr" [.fresh 0, .fresh 1])]
def i5 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs5, [12, 8, 9])⟩
def s5 : ExecTrace := runStep transition s4 i5
def bs6 : TamarinDyLean.Replay.Bindings := [(⟨"r1", .fresh⟩, .fresh 5)]
def i6 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs6, [])⟩
def s6 : ExecTrace := runStep transition s1 i6
def i7 : transition.Input := ⟨.isend, (.fresh 5 : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def bs8 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 0), (⟨"r1", .msg⟩, .fresh 5), (⟨"x", .msg⟩, .app "xorr" [.fresh 0, .fresh 1])]
def i8 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs8, [10, 4])⟩
def s8 : ExecTrace := runStep transition s7 i8
def i9 : transition.Input := ⟨.isend, (.app "h" [.app "xorr" [.fresh 0, .app "xorr" [.fresh 1, .fresh 5]]] : GTerm).eval sig⟩
def s9 : ExecTrace := runStep transition s8 i9
def bs10 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 0), (⟨"k1", .fresh⟩, .fresh 17), (⟨"kp", .fresh⟩, .fresh 1), (⟨"r1", .fresh⟩, .fresh 5), (⟨"xoredhash", .msg⟩, .app "h" [.app "xorr" [.fresh 0, .app "xorr" [.fresh 1, .fresh 5]]])]
def i10 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs10, [7, 3, 16])⟩
def s10 : ExecTrace := runStep transition s9 i10
def bs11 : TamarinDyLean.Replay.Bindings := [(⟨"r1", .fresh⟩, .fresh 21)]
def i11 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs11, [])⟩
def s11 : ExecTrace := runStep transition s10 i11
def i12 : transition.Input := ⟨.isend, (.app "xorr" [.fresh 1, .app "xorr" [.fresh 17, .fresh 21]] : GTerm).eval sig⟩
def s12 : ExecTrace := runStep transition s11 i12
def bs13 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 0), (⟨"r1", .msg⟩, .app "xorr" [.fresh 1, .app "xorr" [.fresh 17, .fresh 21]]), (⟨"x", .msg⟩, .app "xorr" [.fresh 0, .fresh 1])]
def i13 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs13, [26, 12])⟩
def s13 : ExecTrace := runStep transition s12 i13
def i14 : transition.Input := ⟨.isend, (.app "h" [.app "xorr" [.fresh 0, .app "xorr" [.fresh 17, .fresh 21]]] : GTerm).eval sig⟩
def s14 : ExecTrace := runStep transition s13 i14
def bs15 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 0), (⟨"k1", .fresh⟩, .fresh 33), (⟨"kp", .fresh⟩, .fresh 17), (⟨"r1", .fresh⟩, .fresh 21), (⟨"xoredhash", .msg⟩, .app "h" [.app "xorr" [.fresh 0, .app "xorr" [.fresh 17, .fresh 21]]])]
def i15 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs15, [23, 19, 32])⟩
def s15 : ExecTrace := runStep transition s14 i15
theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Setup.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "a") _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig tag1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.app "pair" [.pub "a", .sent 10]) _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig tag2.deep bs5 (by native_decide) (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r1 i6 (TamarinDyLean.Replay.wf sig reader1.deep bs6 (by native_decide) (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.sent 8) _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (TamarinDyLean.Replay.wf sig tag1.deep bs8 (by native_decide) (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (Deriv.sound sig s8 (.sent 14) _ (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (TamarinDyLean.Replay.wf sig reader2.deep bs10 (by native_decide) (by native_decide))
theorem r11 : s11.Reachable transition := reachable_step r10 i11 (TamarinDyLean.Replay.wf sig reader1.deep bs11 (by native_decide) (by native_decide))
theorem r12 : s12.Reachable transition := reachable_step r11 i12 (Deriv.sound sig s11 (.app "xorr" [.sent 24, .app "fst" [.sent 20]]) _ (by native_decide))
theorem r13 : s13.Reachable transition := reachable_step r12 i13 (TamarinDyLean.Replay.wf sig tag1.deep bs13 (by native_decide) (by native_decide))
theorem r14 : s14.Reachable transition := reachable_step r13 i14 (Deriv.sound sig s13 (.sent 30) _ (by native_decide))
theorem r15 : s15.Reachable transition := reachable_step r14 i15 (TamarinDyLean.Replay.wf sig reader2.deep bs15 (by native_decide) (by native_decide))

#tamarin_model_correspondence

theorem linear5 : Linear TamarinDyLean.DFact s5 := linear_of_nodup s5 (by native_decide)
theorem restrictions5 : theoryData.restrictionsHold s5 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem recentalive_reader_refutation : ¬ recentalive_reader := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s5) (by native_decide)
    (((semantics_iff recentalive_reader.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s5 r5 linear5 restrictions5)

theorem linear15 : Linear TamarinDyLean.DFact s15 := linear_of_nodup s15 (by native_decide)
theorem restrictions15 : theoryData.restrictionsHold s15 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem WA_tag_refutation : ¬ WA_tag := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s15) (by native_decide)
    (((semantics_iff WA_tag.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s15 r15 linear15 restrictions15)

end LD07.Attack
