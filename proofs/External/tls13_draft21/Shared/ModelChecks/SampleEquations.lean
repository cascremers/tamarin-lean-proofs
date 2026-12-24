import External.tls13_draft21.Shared.ModelChecks.Observations
import External.tls13_draft21.Shared.Secrecy.Weights

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TLS13Draft21.SampleEquations
open Tamarin.Semantics Marks Ordinary

abbrev power (x y : M) : M := .app "exp" [x,y]
abbrev g : M := .pub "group1".toUTF8

theorem verify (x y : M) :
    cls (.app "verify" [.app "sign" [x,y],x,.app "pk" [y]]) = cls (.app "true" []) :=
  Msg.cls_eq_iff.mpr (.inst (List.getElem_mem (n := 7) (by decide)) (fun n => if n = 0 then x else y))

theorem exchange (x y z : M) :
    cls (power (power x y) z) = cls (power (power x z) y) := by
  have combine (a b : M) : EqE E (power (power x a) b) (power x (.app "mult" [a,b])) :=
    .inst (List.getElem_mem (n := 10) (by decide)) (fun n => if n = 0 then x else if n = 1 then a else b)
  have swap : EqE E (.app "mult" [y,z]) (.app "mult" [z,y]) :=
    .inst (List.getElem_mem (n := 9) (by decide)) (fun n => if n = 0 then y else z)
  exact Msg.cls_eq_iff.mpr ((combine y z).trans ((EqE.cong "exp" [x] [] swap).trans (combine z y).symm))

private theorem differentPower {x : M}
    (seen : (Weights.view (fun _ => true) (cls x) []).2 2 = false) : cls x ≠ cls g := by
  intro eq
  rw [eq] at seen
  exact Bool.noConfusion (show true = false from seen)

theorem one (x : FV) : cls (power g (.fresh x)) ≠ cls g := differentPower rfl

theorem two (x y : FV) : cls (power (power g (.fresh x)) (.fresh y)) ≠ cls g := differentPower rfl

#tamarin_check_axioms verify
#tamarin_check_axioms exchange
#tamarin_check_axioms one
#tamarin_check_axioms two
end TLS13Draft21.SampleEquations
