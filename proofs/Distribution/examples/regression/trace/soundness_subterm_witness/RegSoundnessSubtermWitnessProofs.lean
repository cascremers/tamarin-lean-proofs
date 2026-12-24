/-
  Design document §16 (D70): the three exists-trace lemmas of
  `examples/regression/trace/soundness-subterm-witness.spthy` that Tamarin verifies and whose
  formulas use `<<` (`public_subterm`, `opaque_subterm`, `absent_subterm`), on the traces of the
  replay (design document §14, item 25). The replay cannot prove them: a formula with `<<` has no
  `deep_iff`, so here the formula is proven directly: the actions by `actionAt_iff` on the
  concrete trace, `<<` by `StrictSubterm.arg`, and its negation for a public name (no strict
  subterms).
-/
import Distribution.examples.regression.trace.soundness_subterm_witness.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace SoundnessSubtermWitness

#tamarin_proof_traces

#tamarin_disjointness

theorem sig_known : KnownEqs sig := KnownEqs.of_check (by decide) (fun _ => rfl) (by decide)

theorem eh (xs : List Bytes) : app sig "h" xs = node "h" xs := app_reserved sig_known rfl (by decide) (by decide)

/-- A strict subterm lies below an application. -/
theorem strictSubterm_app {x y : Bytes} (h : StrictSubterm x y) : ∃ v, y.view? AppF = some v := by
  induction h with
  | arg hv _ => exact ⟨_, hv⟩
  | union hv _ _ _ => exact ⟨_, hv⟩
  | trans _ _ _ ih2 => exact ih2

/-- A public name has no strict subterms. -/
theorem not_strictSubterm_pub {x : Bytes} {s : String} : ¬ StrictSubterm x (pub s) := fun h => by
  obtain ⟨v, hv⟩ := strictSubterm_app h
  rw [view_none_of_pub bytes_disjoint (isPub_pub s)] at hv
  cases hv

/-- `x << h(x)`. -/
theorem sub_h (x : Bytes) : StrictSubterm x h(x) := .arg (by rw [eh]; exact node_view _ _) (by simp)

namespace PublicSubterm

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, (.app "h" [.pub "a"] : GTerm).eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "h" [.pub "a"]) _ (by native_decide))
def i2 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.app "h" [.pub "a"] : GTerm).eval sig } : Recv.Vars), [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (GTerm.isNormal_eval sig (.app "h" [.pub "a"]) (by native_decide))

theorem reachable : s2.Reachable transition := r2

theorem linear : Linear Action s2 := linear_of_nodup s2 (by native_decide)
end PublicSubterm

namespace OpaqueSubterm

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨2, by decide⟩, ((⟨⟩ : PublishHash.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (trivial)
def i2 : transition.Input := ⟨.isend, (.app "h" [.fresh 0] : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.sent 2) _ (by native_decide))
def i3 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.app "h" [.fresh 0] : GTerm).eval sig } : Recv.Vars), [4])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (GTerm.isNormal_eval sig (.app "h" [.fresh 0]) (by native_decide))

theorem reachable : s3.Reachable transition := r3

theorem linear : Linear Action s3 := linear_of_nodup s3 (by native_decide)
end OpaqueSubterm

namespace AbsentSubterm

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨0, by decide⟩, ((⟨⟩ : Gen.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (trivial)
def i2 : transition.Input := ⟨.isend, (.pub "?x" : GTerm).eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (Deriv.sound sig s1 (.pub "?x") _ (by native_decide))
def i3 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := (.pub "?x" : GTerm).eval sig } : Recv.Vars), [3])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition := reachable_step r2 i3 (GTerm.isNormal_eval sig (.pub "?x") (by native_decide))

theorem reachable : s3.Reachable transition := r3

theorem linear : Linear Action s3 := linear_of_nodup s3 (by native_decide)
end AbsentSubterm

theorem public_subterm_proof : public_subterm :=
  ⟨PublicSubterm.s2, PublicSubterm.reachable, PublicSubterm.linear, Restrictions.of_eval _ rfl,
    h(pub "a"), 2, (actionAt_iff _ _ _).2 (by native_decide), rfl, sub_h _⟩

theorem opaque_subterm_proof : opaque_subterm :=
  ⟨OpaqueSubterm.s3, OpaqueSubterm.reachable, OpaqueSubterm.linear, Restrictions.of_eval _ rfl,
    (.fresh 0 : GTerm).eval sig, h((.fresh 0 : GTerm).eval sig), 1, 5, (actionAt_iff _ _ _).2 (by native_decide),
    (actionAt_iff _ _ _).2 (by native_decide), rfl, sub_h _⟩

theorem absent_subterm_proof : absent_subterm :=
  ⟨AbsentSubterm.s3, AbsentSubterm.reachable, AbsentSubterm.linear, Restrictions.of_eval _ rfl,
    (.fresh 0 : GTerm).eval sig, pub "?x", 1, 4, (actionAt_iff _ _ _).2 (by native_decide),
    (actionAt_iff _ _ _).2 (by native_decide), not_strictSubterm_pub⟩

end SoundnessSubtermWitness
