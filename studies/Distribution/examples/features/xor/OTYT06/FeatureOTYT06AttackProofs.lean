import Distribution.examples.features.xor.OTYT06.ReplayModel
import TamarinDyLean.Replay.Semantics

set_option tamarin.corpusLemmas true

namespace OTYT06.Replay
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
theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig Setup.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "a") _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig tag1.deep bs3 (by native_decide) (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.pub "b") _ (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (TamarinDyLean.Replay.wf sig tag2.deep bs5 (by native_decide) (by native_decide))

#tamarin_model_correspondence

theorem linear5 : Linear TamarinDyLean.DFact s5 := linear_of_nodup s5 (by native_decide)
theorem restrictions5 : theoryData.restrictionsHold s5 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem recentalive_reader_refutation : ¬ recentalive_reader := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s5) (by native_decide)
    (((semantics_iff recentalive_reader.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s5 r5 linear5 restrictions5)

end OTYT06.Replay
