import Distribution.examples.experiments.A_GDH2.Theory
import TamarinDyLean.Replay.Semantics

set_option tamarin.corpusLemmas true

#tamarin_dylean A_GDH_2.deep as A_GDH_2.Replay
namespace A_GDH_2.Replay
open DY Tamarin
set_option maxRecDepth 8192

def s0 : ExecTrace := Trace.empty
def bs1 : TamarinDyLean.Replay.Bindings := [(⟨"k", .fresh⟩, .fresh 0), (⟨"A", .pub⟩, .pub "$A")]
def i1 : transition.Input := ⟨.rule ⟨1, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs1, [])⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ra", .fresh⟩, .fresh 3), (⟨"A", .pub⟩, .pub "$A")]
def i2 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.pub "g" : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"kad", .fresh⟩, .fresh 0), (⟨"ra", .fresh⟩, .fresh 3), (⟨"X", .msg⟩, .pub "g"), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$A"), (⟨"C", .pub⟩, .pub "$A"), (⟨"D", .pub⟩, .pub "$A")]
def i4 : transition.Input := ⟨.rule ⟨4, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [5, 8, 2])⟩
def s4 : ExecTrace := runStep transition s3 i4
def i5 : transition.Input := ⟨.isend, (.app "exp" [.pub "g", .fresh 3] : GTerm).eval sig⟩
def s5 : ExecTrace := runStep transition s4 i5
def i6 : transition.Input := ⟨.isend, (.pub "g" : GTerm).eval sig⟩
def s6 : ExecTrace := runStep transition s5 i6
def i7 : transition.Input := ⟨.isend, (.pub "g" : GTerm).eval sig⟩
def s7 : ExecTrace := runStep transition s6 i7
def i8 : transition.Input := ⟨.isend, (.pub "g" : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
def bs9 : TamarinDyLean.Replay.Bindings := [(⟨"kad", .fresh⟩, .fresh 0), (⟨"kbd", .fresh⟩, .fresh 0), (⟨"kcd", .fresh⟩, .fresh 0), (⟨"rd", .fresh⟩, .fresh 18), (⟨"Xa", .msg⟩, .app "exp" [.pub "g", .fresh 3]), (⟨"Xb", .msg⟩, .pub "g"), (⟨"Xc", .msg⟩, .pub "g"), (⟨"Xd", .msg⟩, .pub "g"), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$A"), (⟨"C", .pub⟩, .pub "$A"), (⟨"D", .pub⟩, .pub "$A")]
def i9 : transition.Input := ⟨.rule ⟨9, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs9, [11, 13, 15, 17, 2, 2, 2])⟩
def s9 : ExecTrace := runStep transition s8 i9
def i10 : transition.Input := ⟨.isend, (.app "exp" [.pub "g", .app "mult" [.fresh 0, .fresh 3]] : GTerm).eval sig⟩
def s10 : ExecTrace := runStep transition s9 i10
theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (TamarinDyLean.Replay.wf sig A_GDH_2.setup_sym_key_refl.deep bs1 (by native_decide) (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig A_GDH_2.roleA1.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.pub "g") _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig A_GDH_2.roleA2.deep bs4 (by native_decide) (by native_decide))
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (Deriv.sound sig s4 (.sent 6) _ (by native_decide))
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (Deriv.sound sig s5 (.pub "g") _ (by native_decide))
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (Deriv.sound sig s6 (.pub "g") _ (by native_decide))
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.pub "g") _ (by native_decide))
theorem r9 : s9.Reachable transition := reachable_step r8 i9 (TamarinDyLean.Replay.wf sig A_GDH_2.roleD.deep bs9 (by native_decide) (by native_decide))
theorem r10 : s10.Reachable transition := reachable_step r9 i10 (Deriv.sound sig s9 (.app "fst" [.sent 20]) _ (by native_decide))

#tamarin_model_correspondence

theorem reachable : s10.Reachable transition := r10
theorem linear : Linear TamarinDyLean.DFact s10 := linear_of_nodup s10 (by native_decide)
theorem restrictions_hold : theoryData.restrictionsHold s10 :=
  TamarinDyLean.Replay.restrictions _ _ (by native_decide)

theorem gk_secrecy_refutation : ¬ gk_secrecy := fun h =>
  TamarinDyLean.ev_false (actionAt_iff s10) (by native_decide)
    (((semantics_iff gk_secrecy.deep
      (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h)
      s10 reachable linear restrictions_hold)

end A_GDH_2.Replay
