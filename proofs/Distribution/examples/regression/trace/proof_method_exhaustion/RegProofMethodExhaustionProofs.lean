/-
  Design document §16 (D70): `sibling` of `examples/regression/trace/proof-method-exhaustion.spthy`,
  an exists-trace lemma that Tamarin verifies (`Ex x y #i. Seen(x, y)@i & x << y`). The replay's
  trace instantiates Tamarin's free variable `y` as the public name `'?y'`, which has no strict
  subterms, so it is no witness, and a formula with `<<` has no `deep_iff`. The witness here is
  written by hand: the attacker sends `<'public', 'z'>`, which `B_Public` receives, and
  `'public' << <'public', 'z'>`.
-/
import Distribution.examples.regression.trace.proof_method_exhaustion.Theory
import TamarinDyLean.ProtocolProofs.ProofSetup

open DY Tamarin
open Tamarin.Notation

namespace ProofMethodExhaustion

#tamarin_proof_traces

theorem sig_known : KnownEqs sig := KnownEqs.of_check (by decide) (fun _ => rfl) (by decide)

theorem pair2 (a b : Bytes) : ⟪a, b⟫ = node "pair" [a, b] := by
  rw [tuple_cons sig_known rfl]; rfl

namespace Witness

def m : GTerm := .app "pair" [.pub "public", .pub "z"]

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.isend, m.eval sig⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (Deriv.sound sig s0 (.app "pair" [.pub "public", .pub "z"]) _ (by native_decide))
def i2 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ x := m.eval sig } : B_Public.Vars), [1])⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition := reachable_step r1 i2 (GTerm.isNormal_eval sig m (by native_decide))

theorem linear : Linear Action s2 := linear_of_nodup s2 (by native_decide)

end Witness

theorem sibling_proof : sibling :=
  ⟨Witness.s2, Witness.r2, Witness.linear, Restrictions.of_eval _ rfl, pub "public", ⟪pub "public", pub "z"⟫, 2,
    (actionAt_iff _ _ _).2 (by native_decide), by rw [pair2]; exact .arg (node_view _ _) (by simp)⟩

end ProofMethodExhaustion
