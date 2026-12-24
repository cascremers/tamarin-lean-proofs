/-
  Lean checks the following traces found with `--auto-sources`.
  `reachability_left` (verified (8 steps))
  of `examples/features/auto-sources/tamarin-repo/loops/RFID_Simple-without-SL.spthy`, on which Tamarin times out within the corpus's limits (`results/replay.tsv` status
  `tamarin-timeout`). The replay runs Tamarin without `--auto-sources` (the option that the theories
  of `features/auto-sources` are written for); with it, Tamarin finds the traces above. The replay
  turned each into the Lean proof or refutation
  below, unchanged except that the replay's `#eval` checks are left out and each replay has a
  namespace of its own. Before the replay, the `AUTO_…` actions that `--auto-sources` adds to the
  rules (for the sources lemmas it generates) are dropped from Tamarin's graph, so the trace is one
  of the theory's own rules.
-/
import Distribution.examples.features.auto_sources.tamarin_repo.loops.RFID_Simple_without_SL.BeyondRFIDSimpleNoSL

namespace RFID_Simple.Replay_reachability_left
open DY Tamarin

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨0, by decide⟩, ((⟨⟩ : GenKey.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (trivial)
def i2 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ sk := (.fresh 0 : GTerm).eval sig } : Alice.Vars), [3])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (GTerm.isNormal_eval sig (.fresh 0) (by native_decide))
def i3 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ sk := (.fresh 0 : GTerm).eval sig } : Alice.Vars), [8])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (GTerm.isNormal_eval sig (.fresh 0) (by native_decide))
def i4 : transition.Input := ⟨.isend, (.app "aenc" [.app "pair" [.fresh 10, .fresh 11], .app "pk" [.fresh 0]] : GTerm).eval sig⟩
def s4 : ExecTrace := runStep transition s3 i4
theorem r4 : s4.Reachable transition := reachable_step r3 i4 (Deriv.sound sig s3 (.sent 14) _ (by native_decide))
def i5 : transition.Input := ⟨.rule ⟨2, by decide⟩, (({ sk := (.fresh 0 : GTerm).eval sig } : DeviceToBob.Vars), [2, 13])⟩
def s5 : ExecTrace := runStep transition s4 i5
theorem r5 : s5.Reachable transition := reachable_step r4 i5 (GTerm.isNormal_eval sig (.fresh 0) (by native_decide))
def i6 : transition.Input := ⟨.rule ⟨3, by decide⟩, (({ sk := (.fresh 0 : GTerm).eval sig } : Select_Left.Vars), [18])⟩
def s6 : ExecTrace := runStep transition s5 i6
theorem r6 : s6.Reachable transition := reachable_step r5 i6 (GTerm.isNormal_eval sig (.fresh 0) (by native_decide))
def i7 : transition.Input := ⟨.rule ⟨5, by decide⟩, (({ sk := (.fresh 0 : GTerm).eval sig, x := (.fresh 10 : GTerm).eval sig, y := (.fresh 11 : GTerm).eval sig } : Decrypt_Left.Vars), [20, 16])⟩
def s7 : ExecTrace := runStep transition s6 i7
theorem r7 : s7.Reachable transition := reachable_step r6 i7 (⟨GTerm.isNormal_eval sig (.fresh 0) (by native_decide), GTerm.isNormal_eval sig (.fresh 10) (by native_decide), GTerm.isNormal_eval sig (.fresh 11) (by native_decide)⟩)
def i8 : transition.Input := ⟨.isend, (.fresh 10 : GTerm).eval sig⟩
def s8 : ExecTrace := runStep transition s7 i8
theorem r8 : s8.Reachable transition := reachable_step r7 i8 (Deriv.sound sig s7 (.sent 22) _ (by native_decide))

theorem reachable : s8.Reachable transition := r8

theorem linear : Linear Action s8 := linear_of_nodup s8 (by native_decide)

-- @@PROOF@@
/- The lemma, or its negation, proven on the replayed trace: the restrictions and the formula by `TamarinDyLean.ev`. -/
theorem restrictions_hold : Restrictions s8 := Restrictions.of_eval s8 (by native_decide)
theorem proof : RFID_Simple.reachability_left := ⟨s8, reachable, linear, restrictions_hold, (RFID_Simple.reachability_left.deep_iff s8).2 (TamarinDyLean.ev_true (actAt_iff s8) (by native_decide))⟩
end RFID_Simple.Replay_reachability_left

namespace RFID_Simple

theorem reachability_left_proof : reachability_left := Replay_reachability_left.proof

end RFID_Simple
