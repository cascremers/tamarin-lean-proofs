/-
  A theory with two declared AC symbols that have element destructors, certified end to end
  from Tamarin's proof with `holds_of_certS_ac_checked` (`Cert/Algebra/Main.lean`). The module
  is built by name (`lake build TamarinTests.CertACElem`).

  The theory below corresponds to the proof record `certs/CertACElem.made_secret.json`.

      functions: add/2 [AC], addD/1 [destructor], mul/2 [AC], mulD/1 [destructor], h/1
      equations: addD(add(x, y)) = x, mulD(mul(x, y)) = x
      rule Gen: [ Fr(~a), Fr(~b) ] --[ Made(~a, ~b) ]-> [ Out(add(h(~a), mul(~b, 'c'))) ]
      lemma made_secret: "All a b #i #j. Made(a, b) @ i & K(a) @ j ==> F"

  The signature is the one the reader gives: `addD` and `mulD` are function symbols and
  destructors (`Signature.destructors`), the two equations are not among the stated equations
  but are recorded as the element destructors of `add` and `mul` (`ACSym.elem`). The attacker
  takes the sum apart with Tamarin's rules `d_0_addD` and `d_0_mulD` (`elemRules`,
  `Cert/Deduction.lean`), which the proof uses (the `#guard`s below), and has no construction
  rule for `addD` and `mulD`.

  The hypotheses are evaluated as in `TamarinTests/CertAC.lean`; `native_decide` is used for
  the check of the certificate (`checkS`) only, which evaluates the builder.
-/
import TamarinTests.CertFixtures
import TamarinCert.Algebra.Main
import TamarinCert.Algebra.Literal

set_option autoImplicit false

namespace CertACElem

open CertFixtures Tamarin.Semantics Tamarin.Cert Tamarin.Cert.Builder Tamarin.Cert.Algebra Tamarin.Cert.NormalForm

def sig : Signature :=
  (Signature.pairing.merge Signature.hashing).merge
    { funs := [⟨"add", 2, false⟩, ⟨"addD", 1, false⟩, ⟨"mul", 2, false⟩, ⟨"mulD", 1, false⟩]
      destructors := ["addD", "mulD"]
      ac := [{ name := "add", elem := some "addD" }, { name := "mul", elem := some "mulD" }] }

private def af : TheoryTerm := .var ⟨"a", .fresh⟩
private def bf : TheoryTerm := .var ⟨"b", .fresh⟩
private def a : TheoryTerm := .var ⟨"a", .msg⟩
private def b : TheoryTerm := .var ⟨"b", .msg⟩

def genRule : Rule :=
  { name := "Gen"
    premises := [⟨"Fr", false, [af]⟩, ⟨"Fr", false, [bf]⟩]
    actions := [⟨"Made", false, [af, bf]⟩]
    conclusions := [⟨"Out", false, [.app "add" [.app "h" [af], .app "mul" [bf, .pub "c"]]]⟩] }

def madeSecret : Lemma :=
  { name := "made_secret"
    traceQuantifier := .allTraces
    formula :=
      .all (.msg ⟨"a", .msg⟩) (.all (.msg ⟨"b", .msg⟩) (.all (.time ⟨"i"⟩) (.all (.time ⟨"j"⟩)
        (.imp (.and (.action ⟨"Made", false, [a, b]⟩ ⟨"i"⟩) (.action ⟨"K", false, [a]⟩ ⟨"j"⟩))
          .false)))) }

def theory : Theory := ⟨sig, [genRule], [], [madeSecret]⟩

/-- The families of substitutions of the rule, from the library's search. -/
def fams : List (List TamarinAlgebra.Api.Subst) := eval_lit% (variantFamilies theory 100).getD []

/-- The variants of the rule, from the family that `tamarin-algebra` checks: the rule as
    written. -/
def V : List Rule := (checkVariants theory 100000 100 fams).getD []

/-- The certificate that the builder makes from Tamarin's export, over the variants. -/
def built : GF × List SrcCert × Cert :=
  certOf (buildFixture (theory.withRules V) madeSecret (include_str "certs/CertACElem.made_secret.json"))

/-- The guarded form of the negated lemma. -/
def g : GF := (convert 100 true madeSecret.formula).getD gfalse

/-- The rules of the nodes that the chain steps of a certificate add, by their references. -/
partial def chainRefs {C : Type} (T : Theory) : CertTree Step C → List RuleRef
  | .leaf _ => []
  | .step s cs =>
    (match s with
      | .chain _ _ _ cases => cases.filterMap fun c => ((dgRules .std T)[c.rule]?).map (·.ref)
      | _ => []) ++ cs.flatMap (chainRefs T)

/-- The rules of the chain steps of the certificate and of its sources. -/
def allChainRefs : List RuleRef :=
  chainRefs (theory.withRules V) built.2.2 ++
    built.2.1.flatMap fun d => d.trees.flatMap (chainRefs (theory.withRules V))

/-! ## The hypotheses, by evaluation -/

theorem sigOk : sigCertBOk sig = true := by decide +kernel
theorem rulesOk : theory.rules.all (Rule.inFragment theory.sig) = true := by decide +kernel
theorem resOk : theory.restrictions.all noKU = true := by decide
theorem lemmaOk : noKU madeSecret.formula = true := by decide
theorem pairOk : pairingOk sig = true := by decide +kernel
theorem groundOk : groundRhsOk sig = true := by decide +kernel
theorem conv : convert 100 true madeSecret.formula = some g := rfl

set_option maxRecDepth 100000 in
set_option cbv.maxSteps 5000000 in
set_option maxHeartbeats 4000000 in
theorem canonOk : sigChecks sig 100000 = true := by cbv

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem checkedV : (checkVariants theory 100000 100 fams).isSome = true := by
  rw [← checkVariantsK_eq]
  decide +kernel

theorem V_eq : checkVariants theory 100000 100 fams = some V := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp checkedV
  simp [V, hv]

/-- The certificate checks with the hybrid unifier, over the checked variants. -/
theorem checked :
    checkS (hybridUnifier theory.sig) (theory.withRules V) [] built.2.1 built.2.2 (.ofGFs [g]) = true := by
  native_decide

-- the destructors are the element destructors of the two AC symbols
#guard destructorsElem sig
-- the element rules under Tamarin's names, and no construction rule for a destructor
#guard (elemRules sig).map (·.ref) == [.destr "_0_addD", .destr "_0_mulD"]
#guard (elemRules sig).map (·.rule.name) == ["d_0_addD", "d_0_mulD"]
#guard !(ndRules sig).any fun r => r.ref == .constr "addD" || r.ref == .constr "mulD"
#guard (ndRules sig).any fun r => r.ref == .constr "add"
-- a destructor that is not an element destructor, or that a stated equation applies, is
-- outside the fragment
#guard !sigCertBOk { sig with destructors := ["addD", "mulD", "h"] }
#guard !sigCertBOk { sig with destructors := ["addD", "mulD", "fst"], ac := sig.ac ++ [{ name := "h", elem := some "fst" }] }
-- a term with a destructor symbol may have a `KD` node (the attacker does not construct it:
-- for `[ ] --> [ Out(addD('c')) ]` the attacker knows `addD('c')` from the message only), so
-- the step for Tamarin's ForbiddenKD refuses it; for a symbol with a construction rule it applies
#guard !neverFP sig (.app "addD" [.pub "c"]) && neverFP sig (.app "add" [.pub "c", .pub "d"])
#guard (forbiddenKDStep theory ⟨"i"⟩ (.app "addD" [.pub "c"])
  { nodes := [⟨⟨"i"⟩, .irecv, [outFact (.app "addD" [.pub "c"])], [], [kdFact (.app "addD" [.pub "c"])]⟩] }).isNone
#guard (forbiddenKDStep theory ⟨"i"⟩ (.app "h" [.pub "c"])
  { nodes := [⟨⟨"i"⟩, .irecv, [outFact (.app "h" [.pub "c"])], [], [kdFact (.app "h" [.pub "c"])]⟩] }).isSome
-- Reassociation of a public sum preserves the absence of secrets. A
-- destructor nested under the same public AC symbol still blocks the step.
private def publicSumClosed (x : TheoryTerm) : Bool :=
  let term : TheoryTerm := .app "add" [x, .app "add" [.pub "c", .pub "d"]]
  (forbiddenKDStep theory ⟨"i"⟩ term
    { nodes := [⟨⟨"i"⟩, .irecv, [outFact term], [], [kdFact term]⟩] }).isSome
#guard publicSumClosed (.pub "b")
#guard !publicSumClosed (.app "addD" [.pub "b"])
#guard !publicSumClosed (.var ⟨"b", .msg⟩)

-- the proof takes the sum apart with both element rules
#guard (allChainRefs.contains (.destr "_0_addD")) && allChainRefs.contains (.destr "_0_mulD")
-- the checks of the steps on the rules of the dependency graphs, with the two element rules
#guard rulesDeclared .std theory && kdShape .std theory && destrSub .std theory
-- the rule is its own variant
#guard V.map (·.name) == ["Gen"]

/-! ## The theorem -/

/-- **`made_secret` holds in the semantics of the theory**, by Tamarin's proof: every
    hypothesis of `holds_of_certS_ac_checked` but `ConstInj` is an evaluation. -/
theorem made_secret_holds {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]
    (hci : ConstInj PN) : Holds FN PN theory madeSecret :=
  holds_of_certS_ac_checked (sextra := []) (extra := []) rfl sigOk canonOk rulesOk resOk lemmaOk V_eq pairOk
    groundOk hci conv (fun _ h => by cases h) (fun _ h => by cases h) built.2.1 built.2.2
    checked

#print axioms made_secret_holds

end CertACElem

-- Check every element, even when the first membership constraint cannot close.
namespace CertACElem.Membership
open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.Builder
local instance : Coe String TimepointVar := ⟨fun s => ⟨s⟩⟩
private def thU : Theory := ⟨Signature.multisets.merge Signature.hashing, [], [], []⟩
private def elemClose (kind : Nat) (other : Bool) : Except String Nat := do
  let entry ← Lean.Json.parse r#"{"method":"forbidden KD-fact","witness":{"node":{"n":"q","s":"node","i":0},"conc":0}}"#
  let e : TheoryTerm := .var ⟨"e0", .msg⟩
  let t : TheoryTerm := .app "union" [.pub "a", if kind == 1 then .var ⟨"n", .fresh⟩ else .pub "b"]
  let target := if other then .app "h" [e] else e
  let qs := if other then [Node.mk "q" .irecv [outFact target] [] [kdFact target]] else []
  let i : TimepointVar := if other then "q" else "j"
  let m := ({} : Std.HashMap String Img).insert "q:node" (.n i)
  let Γ : System := {
    nodes := unionNode "j" (.app "union" [t, .pub "c"]) e :: qs,
    disjs := (if kind == 2 then [⟨9, elemAltsT (.var ⟨"z",.msg⟩) e⟩] else []) ++ [⟨7, elemAltsT t e⟩] }
  let (tree, _) ← Builder.contradiction thU {corr := {m}} Γ entry (benvOf thU false false) {}
  let some cert := tree.closedL.bind LCert.toCert | throw "no cert"
  if !(checkS (bU thU) thU [] [] cert Γ) then throw "checker rejected element split"
  let .step (.base (.elemSplit _ 7 _)) cs := tree | throw "expected split"
  pure cs.length
#guard (elemClose 0 false).toOption == some 2
#guard (elemClose 1 false).toOption == none
#guard (elemClose 2 false).toOption == some 2
#guard (elemClose 0 true).toOption == some 2
#guard (elemClose 1 true).toOption == none
#guard (elemClose 2 true).toOption == some 2
end CertACElem.Membership
