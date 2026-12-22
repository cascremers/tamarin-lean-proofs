/-
  The checker's unifier computed by `tamarin-algebra` (`libUnifier`,
  `Cert/Algebra/Unify.lean`), for a signature with a user-declared AC symbol without a unit
  and for the multisets: the checks pass, and the answers are the complete sets modulo the
  axioms (seven unifiers of `add(x, y) = add(a, z)`, none of `add(x, y) = h(z)`), and the
  checks of `sigChecks` (`Cert/Algebra/Query.lean`) pass. The module
  is built by name (`lake build TamarinTests.CertACUnify`).
-/
import TamarinCert.Algebra.Canonical

set_option autoImplicit false

namespace CertACUnify

open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.Algebra Tamarin.Replay.Algebra

def sigAdd : Signature :=
  (Signature.pairing.merge Signature.hashing).merge
    { funs := [⟨"add", 2, false⟩], ac := [{ name := "add" }] }

def sigMs : Signature := Signature.pairing.merge Signature.multisets

private def vx : Var := ⟨"x", .msg⟩
private def vy : Var := ⟨"y", .msg⟩
private def vz : Var := ⟨"z", .msg⟩
private def va : Var := ⟨"a", .msg⟩
private def vw : Var := ⟨"v.0", .msg⟩

private def add (s t : TheoryTerm) : TheoryTerm := .app "add" [s, t]
private def union (s t : TheoryTerm) : TheoryTerm := .app "union" [s, t]

private def count (r : Option (List Subst)) : Option Nat := r.map (·.length)

-- the checks on the encoded signatures
#guard (((Encoding.ofSignature sigAdd []).theory sigAdd).map fun T =>
  symbolChecks (Encoding.ofSignature sigAdd []) T sigAdd (sigSyms sigAdd)) == some true
#guard (((Encoding.ofSignature sigMs []).theory sigMs).map fun T =>
  symbolChecks (Encoding.ofSignature sigMs []) T sigMs (sigSyms sigMs)) == some true

-- the fragment, and the checks behind the facts about the equational theory
-- (`sigChecks`, `Cert/Algebra/Query.lean`): the library certifies both theories
#guard sigCertBOk sigAdd && sigCertBOk sigMs
#guard sigChecks sigAdd 100000 && sigChecks sigMs 100000

-- A variable can take an AC term as its image. Later bindings must update
-- that image, and the final equation should then be reflexive.
private def image := add (.var vy) (.pub "a")
private def ground := add (.pub "b") (.pub "a")
private def bindings : Eqs := [(.var vx, image), (.pub "b", .var vy), (.var vx, ground)]
private def noLib : Unifier := ⟨fun _ _ => none⟩
#guard hybridRun ["add"] noLib [vx, vy] bindings == some [[(vy, .pub "b"), (vx, ground)]]
#guard bindOnly [] [(.var vy, image)] == none
#guard bindOnly [] [(.var ⟨"n", .fresh⟩, image)] == none

-- Two unequal AC applications still need the library, including after a binding.
private def ambiguous : Eqs :=
  [(.var vw, add (.var vx) (.var vy)), (.var vw, add (.var va) (.var vz))]
#guard hybridRun ["add"] noLib [vw, vx, vy, va, vz] ambiguous == none
#guard count ((hybridUnifier sigAdd).run [vw, vx, vy, va, vz] ambiguous) == some 7

-- syntactic cases
#guard count ((libUnifier sigAdd).run [vx, vy] [(.var vx, .app "h" [.var vy])]) == some 1
#guard count ((libUnifier sigAdd).run [vx, vy, vz]
  [(add (.var vx) (.var vy), .app "h" [.var vz])]) == some 0
-- modulo the axioms
#guard count ((libUnifier sigAdd).run [vx, vy, va, vz]
  [(add (.var vx) (.var vy), add (.var va) (.var vz))]) == some 7
#guard ((libUnifier sigAdd).run [vx, vy]
  [(add (.var vx) (.pub "c"), add (.pub "c") (.var vy))]) == some [[(vx, .var vx), (vy, .var vx)]]
#guard count ((libUnifier sigMs).run [vx, vy, va, vz]
  [(union (.var vx) (.var vy), union (.var va) (.var vz))]) == some 7
-- the new variables of an answer are not variables of the system (`v.0` here)
#guard ((libUnifier sigAdd).run [vx, vy, va, vz, vw]
  [(add (.var vx) (.var vy), add (.var va) (.var vz))]).map (·.all fun σ =>
    σ.all fun b => !(b.2.vars.contains vw)) == some true

-- a step of the checker with this unifier: the equation `add(x, y) = add(a, z)` of a system
-- gives one system for each unifier, and `add(x, y) = h(z)` none
private def thy : Theory := { sig := sigAdd, rules := [], restrictions := [], lemmas := [] }

#guard (eqStep (libUnifier sigAdd) thy (add (.var vx) (.var vy)) (add (.var va) (.var vz))
    { formulas := [.ato (.eq (add (.var vx) (.var vy)) (add (.var va) (.var vz))),
        .ato (.action ⟨"A", false, [.var vx]⟩ ⟨"i"⟩)] }).map (·.length) == some 7
#guard (eqStep (libUnifier sigAdd) thy (add (.var vx) (.var vy)) (.app "h" [.var vz])
    { formulas := [.ato (.eq (add (.var vx) (.var vy)) (.app "h" [.var vz]))] }).map (·.length) ==
  some 0

end CertACUnify
