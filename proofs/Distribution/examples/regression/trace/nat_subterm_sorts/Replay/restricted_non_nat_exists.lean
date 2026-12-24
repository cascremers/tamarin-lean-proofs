-- The replay of Tamarin's trace for lemma `restricted_non_nat_exists` of `examples/regression/trace/nat-subterm-sorts.spthy` (spthy2lean replay,
-- design document §9, D228): the trace and the checks; the theory is `Distribution.examples.regression.trace.nat_subterm_sorts.ReplayModel`. Regenerate instead of editing.
import Distribution.examples.regression.trace.nat_subterm_sorts.ReplayModel

set_option tamarin.corpusLemmas true

namespace NatSubtermSorts.Replay
open DY Tamarin

def s0 : ExecTrace := Trace.empty
def i1 : transition.Input := ⟨.isend, (.pub "a" : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
def i2 : transition.Input := ⟨.isend, (.pub "'11" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
def bs3 : TamarinDyLean.Replay.Bindings := [(⟨"x", .msg⟩, .pub "a"), (⟨"n", .nat⟩, .pub "'11")]
def i3 : transition.Input := ⟨.rule ⟨2, by decide +kernel⟩, (TamarinDyLean.Replay.env sig bs3, [1, 3])⟩
def s3 : ExecTrace := runStep transition s2 i3

theorem r0 : s0.Reachable transition := .base
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.pub "a") _ (by native_decide))
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "'11") _ (by native_decide))
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (TamarinDyLean.Replay.wf sig NatSubtermSorts.Restricted.deep bs3 (by native_decide) (by native_decide))

theorem reachable : s3.Reachable transition := r3

theorem linear : Linear TamarinDyLean.DFact s3 := linear_of_nodup s3 (by native_decide)

#eval IO.println ("@@EVENTS@@\n" ++ "\n".intercalate ((Tamarin.events (A := TamarinDyLean.DFact) s3).map fun (_, e) => e.rule ++ "|" ++ "|".intercalate ((e.actions.map fun a => match a with | .K m => "K(" ++ Tamarin.spthyOf m ++ ")" | .user u => TamarinDyLean.Replay.showFact theoryData u).toArray.qsort (· < ·) |>.toList)))
#eval IO.println ("@@CHECK@@ " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.eval sig s3 NatSubtermSorts.restricted_non_nat_exists.deep.formula) ++ " " ++ TamarinDyLean.Replay.verdict (TamarinDyLean.Replay.restrictionVerdict theoryData s3))
-- @@PROOF@@
#tamarin_model_correspondence
theorem restrictions_hold : theoryData.restrictionsHold s3 := TamarinDyLean.Replay.restrictions _ _ (by native_decide)
theorem proof : NatSubtermSorts.restricted_non_nat_exists := (semantics_iff NatSubtermSorts.restricted_non_nat_exists.deep (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) (by decide +kernel)).2 ⟨s3, reachable, linear, restrictions_hold, TamarinDyLean.ev_true (actionAt_iff s3) (by native_decide)⟩
end NatSubtermSorts.Replay
