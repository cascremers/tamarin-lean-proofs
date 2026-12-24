/-
  Tests of equations that are not subterm-convergent (`equations [convergent]:`, D143): the
  values that `app` builds are the normal forms of Tamarin's rewrite system, where a right-hand
  side can be reducible again; the derived rules that make this so are not equations of the
  theory (`sig.spthy` does not print them).
-/
import TamarinDyLean.ProofFixture

#tamarin_proof_fixture

/- The equations of `regression/trace/issue216.spthy`: `comb` and `transform` rewrite to a
    decryption, which can rewrite again. -/
theory ConvTwoSteps begin
functions: enc/2, dec/2, pdec/2, transform/1, comb/2, plus/2, pk/1
equations [convergent]:
  dec(enc(m, pk(sk)), sk) = m,
  comb(pdec(c, sk1), pdec(c, sk2)) = dec(c, plus(sk1, sk2)),
  transform(pdec(c, pk)) = dec(c, pk)
rule R: [ Fr(~m), Fr(~a), Fr(~b) ]
  -[ A(comb(pdec(enc(~m, pk(plus(~a, ~b))), ~a), pdec(enc(~m, pk(plus(~a, ~b))), ~b))) ]-> [ ]
end

/- Blind signatures (`post17/chaum_unforgeability.spthy`): the right-hand side `sign(m, k)` is
    not a subterm of the left-hand side, but no equation applies to it. -/
theory ConvBlind begin
functions: pk/1, sign/2, checksign/2, blind/2, unblind/2
equations [convergent]: checksign(sign(m, k), pk(k)) = m,
           unblind(blind(m, r), r) = m,
           unblind(sign(blind(m, r), k), r) = sign(m, k)
end

/- Trapdoor commitments (`post17/okamoto_eligibility.spthy`): right-hand sides with defined
    symbols at the root, which never rewrite again for arguments in normal form. -/
theory ConvTrapdoor begin
functions: tdcommit/3, «open»/2, f/4
equations [convergent]:
  «open»(tdcommit(m, r, td), r) = m,
  tdcommit(m2, f(m1, r, td, m2), td) = tdcommit(m1, r, td),
  «open»(tdcommit(m1, r, td), f(m1, r, td, m2)) = m2,
  f(m1, f(m, r, td, m1), td, m2) = f(m, r, td, m2)
end

/- A subterm-convergent equation whose right-hand side is a proper subterm, not a variable
    (as in StatVerif's contract signing and the ECC DAA models). -/
theory ConvSubterm begin
functions: pk/1, sign/2, pcs/3, convertpcs/2
equations: convertpcs(zsk, pcs(sign(xsk, xc), ypk, pk(zsk))) = sign(xsk, xc)
end

-- The derived rules: the two ways in which a decryption appears.
#guard ConvTwoSteps.sig.derived.map (fun r => r.lhs.spthy ++ " = " ++ r.rhs.spthy) =
  ["comb(pdec(enc(x0, pk(plus(x1, x2))), x1), pdec(enc(x0, pk(plus(x1, x2))), x2)) = x0",
   "transform(pdec(enc(x0, pk(x1)), x1)) = x0"]
-- Narrowing finds nothing to derive for the others.
#guard ConvBlind.sig.derived.isEmpty
#guard ConvTrapdoor.sig.derived.isEmpty
#guard ConvSubterm.sig.derived.isEmpty
-- `[convergent]` is kept, the derived rules are not printed.
#guard ConvTwoSteps.sig.spthy = "functions: pair/2, fst/1, snd/1, enc/2, dec/2, pdec/2, transform/1, comb/2, plus/2, pk/1\n" ++
  "equations [convergent]: fst(pair(x0, x1)) = x0, snd(pair(x0, x1)) = x1, dec(enc(x0, pk(x1)), x1) = x0, " ++
  "comb(pdec(x0, x1), pdec(x0, x2)) = dec(x0, plus(x1, x2)), transform(pdec(x0, x1)) = dec(x0, x1)"
#guard (ConvSubterm.sig.spthy.splitOn "[convergent]").length == 1
-- A proper subterm on the right is subterm-convergent: the normaliser theorem and the semantics
-- fragment cover it; the other right-hand sides are not.
#guard ConvSubterm.sig.subtermConvergent
#guard !ConvBlind.sig.subtermConvergent && !ConvTwoSteps.sig.subtermConvergent

namespace ConvTests

open DY Tamarin

def a : Bytes := freshValue 1
def b : Bytes := freshValue 2
def m : Bytes := freshValue 3

section TwoSteps
open ConvTwoSteps
def c : Bytes := app sig "enc" [m, app sig "pk" [app sig "plus" [a, b]]]
-- Two rewrite steps: `comb(…)` becomes `dec(c, plus(a, b))`, which becomes `m`.
#guard app sig "comb" [app sig "pdec" [c, a], app sig "pdec" [c, b]] = m
#guard app sig "transform" [app sig "pdec" [app sig "enc" [m, app sig "pk" [a]], a]] = m
-- One step: the decryption key does not fit.
#guard app sig "comb" [app sig "pdec" [c, a], app sig "pdec" [c, a]] =
  node "dec" [c, node "plus" [a, a]]
#guard app sig "transform" [app sig "pdec" [app sig "enc" [m, app sig "pk" [a]], b]] =
  node "dec" [app sig "enc" [m, app sig "pk" [a]], b]
end TwoSteps

section Blind
open ConvBlind
#guard app sig "unblind" [app sig "sign" [app sig "blind" [m, a], b], a] = node "sign" [m, b]
#guard app sig "checksign" [app sig "unblind" [app sig "sign" [app sig "blind" [m, a], b], a],
  app sig "pk" [b]] = m
end Blind

section Trapdoor
open ConvTrapdoor
def fk (m1 r td m2 : Bytes) : Bytes := app sig "f" [m1, r, td, m2]
def tdc (x r td : Bytes) : Bytes := app sig "tdcommit" [x, r, td]
-- Opening a commitment to `a` as `b` with the fake randomness.
#guard app sig "open" [tdc a m b, fk a m b a] = a
#guard tdc b (fk a m b b) b = tdc a m b
#guard app sig "open" [tdc b (fk a m b b) b, fk a m b m] = m
#guard fk b (fk a m b b) b m = fk a m b m
end Trapdoor

section Subterm
open ConvSubterm
#guard app sig "convertpcs" [b, app sig "pcs" [app sig "sign" [a, m], m, app sig "pk" [b]]] =
  node "sign" [a, m]
end Subterm

/-! Narrowing gives up when it does not terminate (`f(s(x)) = s(f(x))` has no finite variants). -/

private def v (n : Nat) : Semantics.EquationTerm := .var n
private def ap (f : String) (args : List Semantics.EquationTerm) : Semantics.EquationTerm := .app f args
def loopRule : Semantics.RRule := ⟨ap "f" [ap "s" [v 0]], ap "s" [ap "f" [v 0]]⟩
#guard match Convergent.derivedRules [loopRule] loopRule with | .error _ => true | .ok _ => false

-- A right-hand side that is reducible as a pattern is normalised.
def gh : Semantics.RRule := ⟨ap "g" [ap "h" [v 0]], v 0⟩
def fgh : Semantics.RRule := ⟨ap "f" [v 0], ap "g" [ap "h" [v 0]]⟩
#guard match Convergent.derivedRules [gh, fgh] fgh with
  | .ok [r] => r.lhs.spthy == "f(x0)" && r.rhs.spthy == "x0" | _ => false

end ConvTests
