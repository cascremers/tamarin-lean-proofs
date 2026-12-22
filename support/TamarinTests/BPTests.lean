/-
  Tests of bilinear pairing: the builtin `bilinear-pairing` brings Diffie-Hellman with it (as in
  Tamarin, whose `enableBP` implies `enableDH`), and the equations of Tamarin's builtin hold for
  the values that `app` builds (its normal form, `Tamarin.bpApp`).
-/
import TamarinDyLean.ProofFixture

#tamarin_proof_fixture

/-! `bilinear-pairing` alone allows `^`, `*` and `1`, as in Tamarin (`Joux.spthy` writes
    `em(XB, XC) ^ ~ekA` with no other builtin). -/

theory BPChecks begin
builtins: bilinear-pairing, hashing
rule R: [ Fr(~a), Fr(~b), In(X) ]
  -[ A(em(X, pmult(~a, "P")) ^ ~b, pmult(~a * 1, X)) ]->
  [ Out(pmult(~a, "P")) ]
end

/-- The signature has Diffie-Hellman and bilinear pairing, and prints both builtins. -/
example : BPChecks.sig.dh = true ∧ BPChecks.sig.bp = true := ⟨rfl, rfl⟩
#guard BPChecks.sig.spthy.startsWith "builtins: diffie-hellman\nbuiltins: bilinear-pairing\n"

-- With `diffie-hellman` declared as well, the signature is the same.
theory BPChecksDH begin
builtins: diffie-hellman, bilinear-pairing, hashing
rule R: [ Fr(~a), Fr(~b), In(X) ]
  -[ A(em(X, pmult(~a, "P")) ^ ~b, pmult(~a * 1, X)) ]->
  [ Out(pmult(~a, "P")) ]
end

#guard BPChecks.sig.spthy = BPChecksDH.sig.spthy
#guard BPChecks.R.msr = BPChecksDH.R.msr

namespace BPChecks.Tests

open DY Tamarin
open Tamarin.Notation

/-- The values of `pmult`, `em`, `exp`, `mult`, `inv` and `one`, with the public points `P`, `Q`
    and the fresh scalars `a`, `b`, `c`. -/
def pm (s p : Bytes) : Bytes := pmult(s, p)
def e (p q : Bytes) : Bytes := em(p, q)
def ex (x y : Bytes) : Bytes := x ^ₜ y
def mu (x y : Bytes) : Bytes := mult(x, y)
def iv (x : Bytes) : Bytes := inv(x)
def one : Bytes := one()
def P : Bytes := pub "P"
def Q : Bytes := pub "Q"
def a : Bytes := freshValue 1
def b : Bytes := freshValue 2
def c : Bytes := freshValue 3

-- Tamarin's rules (`bpRules`): `pmult(1, p) = p`, `pmult(x, pmult(y, p)) = pmult(x*y, p)`,
-- `em(p, pmult(x, q)) = em(p, q)^x`, and `em` is commutative.
#guard pm one P = P
#guard pm a (pm b P) = pm (mu a b) P
#guard e P (pm a Q) = ex (e P Q) a
#guard e (pm a P) Q = ex (e P Q) a
#guard e P Q = e Q P
-- Consequences: scalars commute and cancel, the pairing is bilinear.
#guard pm a (pm b P) = pm b (pm a P)
#guard pm (iv a) (pm a P) = P
#guard pm a (pm (mu b (iv a)) P) = pm b P
#guard e (pm a P) (pm b Q) = ex (e P Q) (mu a b)
#guard e (pm a P) (pm b Q) = e (pm b P) (pm a Q)
#guard e (pm a P) (pm (iv a) Q) = e P Q
#guard ex (e (pm a P) (pm b P)) c = ex (e (pm c P) (pm b P)) a
#guard ex (e (pm a P) (pm b P)) (iv (mu a b)) = e P P
-- Other symbols are not taken apart: a hash of a point is an atom.
#guard pm a h(pm b P) ≠ pm (mu a b) h(P)
#guard e h(pm a P) Q ≠ ex (e h(P) Q) a
-- The normal form: the arguments of `em` sorted (printed sorted, as text).
#guard spthyOf (e (pm a Q) (pm b P)) = "exp(em('P', 'Q'), mult(~n1, ~n2))"
#guard spthyOf (pm (mu b a) (pm c P)) = "pmult(mult(~n1, ~n2, ~n3), 'P')"
#guard spthyOf (pm a (pm (iv a) P)) = "'P'"

end BPChecks.Tests
