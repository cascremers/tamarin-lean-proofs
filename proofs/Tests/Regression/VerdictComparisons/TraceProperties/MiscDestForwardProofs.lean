/-
  A conflicting verdict (`Tests/Regression/VerdictComparisons/TraceProperties/MiscDestForward.spthy`; scan 2, track misc).

  Tamarin (`--prove`, default options): `forward (exists-trace): falsified - no trace found`,
  `never_forward (all-traces): verified`. Both are wrong: rule `Emit` sends the stuck term
  `sdec('a', 'b')` (`dest-symmetric-encryption`: `sdec` is a destructor, design document §14
  item 34), and the attacker sends the message it received to `Recv`.

  Tamarin's normal form forbids a received term without fresh names and private symbols
  (`hasForbiddenKD` in `Theory/Constraint/Solver/Contradictions.hs`: a `KD(t)` fact with
  `neverContainsFreshPriv t`), on the assumption that the attacker can construct such a term
  (`KU`). With a destructor it cannot: there is no construction rule `c_sdec`, and
  `sdec('a', 'b')` does not reduce. So Tamarin's attacker neither receives nor builds it: its proof
  of `forward` is `solve( !KU( sdec('a', 'b') ) @ #vk )` with no case. With a fresh name in the
  stuck term (`sdec(~n, 'b')`) Tamarin finds the trace; with `fst('a')` (`dest-pairing`), a user
  destructor `absent('c')`, or `sdec('a', 'b')` inside a pair it does not (checked with Tamarin).

  The trace (built by hand, in the replay's form): `Emit`, the attacker sends the message that
  `Emit` sent (`Deriv.sent`), `Recv`.
-/
import Regression.VerdictComparisons.TraceProperties.MiscDestForward

namespace MiscDestForward.Contra
open DY Tamarin

def stuck : GTerm := .app "sdec" [.pub "a", .pub "b"]

def s0 : ExecTrace := Trace.empty
theorem r0 : s0.Reachable transition := .base
def i1 : transition.Input := ⟨.rule ⟨0, by decide⟩, ((⟨⟩ : Emit.Vars), [])⟩
def s1 : ExecTrace := runStep transition s0 i1
theorem r1 : s1.Reachable transition := reachable_step r0 i1 (trivial)
def i2 : transition.Input := ⟨.isend, stuck.eval sig⟩
def s2 : ExecTrace := runStep transition s1 i2
theorem r2 : s2.Reachable transition :=
  reachable_step r1 i2 (Deriv.sound sig s1 (.sent 1) _ (by native_decide))
def i3 : transition.Input := ⟨.rule ⟨1, by decide⟩, (({ m := stuck.eval sig } : Recv.Vars), [3])⟩
def s3 : ExecTrace := runStep transition s2 i3
theorem r3 : s3.Reachable transition :=
  reachable_step r2 i3 (GTerm.isNormal_eval sig stuck (by native_decide))

theorem reachable : s3.Reachable transition := r3

theorem linear : Linear Action s3 := linear_of_nodup s3 (by native_decide)

theorem restrictions_hold : Restrictions s3 := Restrictions.of_eval s3 (by native_decide)

/-- Tamarin: `forward (exists-trace): falsified - no trace found`. -/
theorem forward_proof : MiscDestForward.forward :=
  ⟨s3, reachable, linear, restrictions_hold,
    (MiscDestForward.forward.deep_iff s3).2 (TamarinDyLean.ev_true (actAt_iff s3) (by native_decide))⟩

/-- Tamarin: `never_forward (all-traces): verified`. -/
theorem never_forward_refutation : ¬ MiscDestForward.never_forward := fun h =>
  TamarinDyLean.ev_false (actAt_iff s3) (by native_decide)
    ((MiscDestForward.never_forward.deep_iff s3).1 (h s3 reachable linear restrictions_hold))

end MiscDestForward.Contra
