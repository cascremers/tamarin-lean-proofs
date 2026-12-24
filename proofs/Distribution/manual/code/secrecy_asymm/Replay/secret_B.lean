-- The replay of Tamarin's trace for lemma `secret_B` of `manual/code/secrecy-asymm.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.manual.code.secrecy_asymm.ReplayModel`. Regenerate instead of editing.
import Distribution.manual.code.secrecy_asymm.ReplayModel

set_option tamarin.corpusLemmas true

namespace secrecy_asym_enc.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "?n" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def bs2 : TamarinDyLean.Replay.Bindings := [(⟨"ltkX", .fresh⟩, .fresh 2), (⟨"X", .pub⟩, .pub "$B")]
def i2 : transition.Input := ⟨.rule ⟨0, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs2, [])⟩
def s2 : ExecTrace := runStep transition s1 i2
def i3 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.pub "$A", .pub "?n"], .app "pk" [.fresh 2]] : GTerm).eval sig⟩
def s3 : ExecTrace := runStep transition s2 i3
def bs4 : TamarinDyLean.Replay.Bindings := [(⟨"ltkB", .msg⟩, .fresh 2), (⟨"na", .msg⟩, .pub "?n"), (⟨"A", .pub⟩, .pub "$A"), (⟨"B", .pub⟩, .pub "$B")]
def i4 : transition.Input := ⟨.rule ⟨3, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs4, [4, 8])⟩
def s4 : ExecTrace := runStep transition s3 i4

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "?n") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (TamarinDyLean.Replay.wf sig secrecy_asym_enc.Register_pk.deep bs2 (by native_decide) (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (Deriv.sound sig s2 (.app "aenc" [.app "pair" [.pub "$A", .pub "?n"], .sent 6]) _ (by native_decide))
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (TamarinDyLean.Replay.wf sig secrecy_asym_enc.B_1_receive.deep bs4 (by native_decide) (by native_decide))

theorem reachable : s4.Reachable transition := r4

theorem linear : Linear TamarinDyLean.DFact s4 := linear_of_nodup s4 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s4).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s4 secrecy_asym_enc.secret_B.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s4))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s4 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem refutation : ¬ secrecy_asym_enc.secret_B := fun h => TamarinDyLean.ev_false (actionAt_iff s4) (by native_decide) (((semantics_iff secrecy_asym_enc.secret_B.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).1 h) s4 reachable linear restrictions_hold)
end secrecy_asym_enc.Replay
