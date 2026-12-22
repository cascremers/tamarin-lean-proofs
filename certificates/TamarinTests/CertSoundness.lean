/-
  Negative tests for invalid proof records and unsupported signatures.
  Run with `lake build TamarinTests.CertSoundness`.

  **2a, 2b: a user AC symbol without equations** (inside the fragment of `sigCertBOk`):

      functions: f/2 [AC]
      rule Setup: [ Fr(~a), Fr(~b) ] --[ S() ]-> [ Out(<~a,~b>), St(~a,~b), L(~a,~b,~b,~a) ]
      rule Check: [ St(a,b), In(f(u,a)), In(f(z,b)), L(a,b,u,z) ] --[ Done() ]-> [ L(a,b,u,z) ]
      lemma never_done: "not Ex #i. Done()@i"

  (2b: three names, `f(u,a,w)`, `f(z,b,y)` and `L(~a,~b,~b,~c,~a,~c)`.) `Done` is reachable
  (`In(f(~b,~a))` twice). Tamarin's proof of `never_done` drops unifiers that exchange the two
  premises of a construction node of `f` and closes cases with `ForbiddenACConstrChain`. The
  checker has neither: the cases of a step are those of a complete set of unifiers
  (`hybridUnifier_sound`), a case goes without a subtree only if, renamed, its whole system is
  that of another case (`Step.sameAs`), and the only symbols that are known by construction
  only are those of `ctorOnly` (the pair, and the built-in union).

  The fixtures for 2a and 2b contain an unsupported contradiction.
  Check that both theories pass the fragment checks, that reconstruction
  fails, and that `checkS` rejects the fallback certificate.

  **1a, 1b, 3: outside the fragment.** A public destructor in a rule's conclusion (1a; 1b with
  Diffie-Hellman) and two user AC symbols with the equations of an exclusive or (3):
  `sigCertBOk` is false for each signature.
-/
import Tamarin.DSL
import TamarinCertCore.Vacuity
import TamarinCertCore.GraphWitness
import TamarinTests.CertFixtures
import TamarinCert.Algebra.Main

set_option autoImplicit false

namespace CertSoundness

open CertFixtures Tamarin.Semantics Tamarin.Cert Tamarin.Cert.Builder Tamarin.Cert.Algebra Tamarin.Cert.NormalForm

/-! ## 2a, 2b -/

def sig : Signature :=
  Signature.pairing.merge { funs := [⟨"f", 2, false⟩], ac := [{ name := "f" }] }

private def fr (n : String) : TheoryTerm := .var ⟨n, .fresh⟩
private def ms (n : String) : TheoryTerm := .var ⟨n, .msg⟩
private def pr (s t : TheoryTerm) : TheoryTerm := .app "pair" [s, t]
private def f (s t : TheoryTerm) : TheoryTerm := .app "f" [s, t]

def neverDone : Lemma :=
  { name := "never_done"
    traceQuantifier := .allTraces
    formula := .not (.ex (.time ⟨"i"⟩) (.action ⟨"Done", false, []⟩ ⟨"i"⟩)) }

def setupA : Rule :=
  { name := "Setup"
    premises := [⟨"Fr", false, [fr "a"]⟩, ⟨"Fr", false, [fr "b"]⟩]
    actions := [⟨"S", false, []⟩]
    conclusions := [⟨"Out", false, [pr (fr "a") (fr "b")]⟩, ⟨"St", false, [fr "a", fr "b"]⟩,
      ⟨"L", false, [fr "a", fr "b", fr "b", fr "a"]⟩] }

def checkA : Rule :=
  { name := "Check"
    premises := [⟨"St", false, [ms "a", ms "b"]⟩, ⟨"In", false, [f (ms "u") (ms "a")]⟩,
      ⟨"In", false, [f (ms "z") (ms "b")]⟩, ⟨"L", false, [ms "a", ms "b", ms "u", ms "z"]⟩]
    actions := [⟨"Done", false, []⟩]
    conclusions := [⟨"L", false, [ms "a", ms "b", ms "u", ms "z"]⟩] }

def theoryA : Theory := ⟨sig, [setupA, checkA], [], [neverDone]⟩

def setupB : Rule :=
  { name := "Setup"
    premises := [⟨"Fr", false, [fr "a"]⟩, ⟨"Fr", false, [fr "b"]⟩, ⟨"Fr", false, [fr "c"]⟩]
    actions := [⟨"S", false, []⟩]
    conclusions := [⟨"Out", false, [pr (fr "a") (pr (fr "b") (fr "c"))]⟩,
      ⟨"L", false, [fr "a", fr "b", fr "b", fr "c", fr "a", fr "c"]⟩,
      ⟨"St", false, [fr "a", fr "b"]⟩] }

def checkB : Rule :=
  { name := "Check"
    premises := [⟨"St", false, [ms "a", ms "b"]⟩, ⟨"In", false, [f (ms "u") (f (ms "a") (ms "w"))]⟩,
      ⟨"In", false, [f (ms "z") (f (ms "b") (ms "y"))]⟩,
      ⟨"L", false, [ms "a", ms "b", ms "u", ms "w", ms "z", ms "y"]⟩]
    actions := [⟨"Done", false, []⟩]
    conclusions := [⟨"L", false, [ms "a", ms "b", ms "u", ms "w", ms "z", ms "y"]⟩] }

def theoryB : Theory := ⟨sig, [setupB, checkB], [], [neverDone]⟩

/-- The guarded form of the negated lemma. -/
def g : GF := (convert 100 true neverDone.formula).getD gfalse

def builtA : Except String (GF × List SrcCert × Cert) :=
  buildFixture theoryA neverDone (include_str "certs/CertSoundness.2a.never_done.json")

def builtB : Except String (GF × List SrcCert × Cert) :=
  buildFixture theoryB neverDone (include_str "certs/CertSoundness.2b.never_done.json")

/-- The message of a failed build. -/
def errorOf (r : Except String (GF × List SrcCert × Cert)) : Option String :=
  match r with
  | .ok _ => none
  | .error e => some e

-- the theories are in the fragment: a checked certificate would prove the false lemma
#guard sigCertBOk sig
#guard theoryA.rules.all (Rule.inFragment theoryA.sig) && theoryB.rules.all (Rule.inFragment theoryB.sig)
#guard pairingOk sig && groundRhsOk sig && noKU neverDone.formula
#guard trivialVariants theoryA && trivialVariants theoryB
#guard (convert 100 true neverDone.formula).isSome
-- the user AC symbol is not known by construction only, and the attacker applies it
#guard ctorOnly sig == ["pair"]
#guard (ndRules sig).any fun r => r.ref == .constr "f"
-- the builder fails on Tamarin's export: there is no proof in it
#guard errorOf builtA ==
  some "the export has no proof (outside Tamarin's exported fragment: contradiction ForbiddenACConstrChain)"
#guard errorOf builtB == errorOf builtA
-- and what stands for a failed build is rejected
#guard !checkS (hybridUnifier sig) theoryA [] (certOf builtA).2.1 (certOf builtA).2.2 (.ofGFs [g])
#guard !checkS (hybridUnifier sig) theoryB [] (certOf builtB).2.1 (certOf builtB).2.2 (.ofGFs [g])

/-- The complete tree for 2a records an attempted permutation of the premise
    variables of `c_f`. The two systems differ in premise order, so `sameAsStep`
    rejects the proposed renaming before reaching the unsupported leaves. -/
def builtAForced : Except String (GF × List SrcCert × Cert) :=
  buildFixture theoryA neverDone (include_str "certs/CertSoundness.2a.forced.never_done.json")

#guard (errorOf builtAForced).any fun e =>
  e.startsWith "system 0 of the checker's 4 (a permutation of unifier 0, by the renaming [(a.3, x.5), (x.5, a.3)]) is not system 2 renamed: the checker rejects sameAs"

/-! ## 1a, 1b, 3: outside the fragment -/

/-- 1a: `functions: d/1 [destructor]`, with `Out(d('c'))` in a rule. -/
def sig1a : Signature :=
  Signature.pairing.merge { funs := [⟨"d", 1, false⟩], destructors := ["d"] }

/-- 1b: as 1a, with `builtins: diffie-hellman`. -/
def sig1b : Signature := sig1a.merge Signature.diffieHellman

/-- 3: `functions: xa/2 [AC,NDC], za/0, xb/2 [AC,NDC], zb/0` with the equations of an
    exclusive or for each. -/
def sig3 : Signature :=
  Signature.pairing.merge
    { funs := [⟨"xa", 2, false⟩, ⟨"za", 0, false⟩, ⟨"xb", 2, false⟩, ⟨"zb", 0, false⟩]
      ac := [{ name := "xa", unit := some "za" }, { name := "xb", unit := some "zb" }] }

#guard !sigCertBOk sig1a && !destructorsElem sig1a
#guard !sigCertBOk sig1b
#guard !sigCertBOk sig3
-- a term with the destructor may have a `KD` node: the step for ForbiddenKD refuses it
#guard !canApply sig1a "d" 1 && !neverFP sig1a (.app "d" [.pub "c"])
#guard !(ndRules sig1a).any fun r => r.ref == .constr "d"

-- Specialization may remove exported alternatives only when the remaining
-- matches cover all checker alternatives.
namespace Aliases

def v : Var := ⟨"v", .msg⟩
def w : Var := ⟨"w", .msg⟩
def u : Var := ⟨"u", .msg⟩
def m : Var := ⟨"m", .msg⟩
def eq : Alt := [(.var v,.var u), (.var w,.var u)]
def sep : Alt := [(.var v,.var u), (.var w,.var m)]
def tau : Subst := [(v,.var u),(w,.var u)]
def other : Subst := [(v,.var u),(w,.var m)]
def env := benvOf ⟨{},[],[],[]⟩ false false
def matchAlts (as : List Alt) (us : List Subst) (specialized : Bool) : Option (List (List Nat)) :=
  (((altCorr [] as [] us specialized).run env).run {}).toOption.map Prod.fst
#guard matchAlts [eq,sep] [other,tau] false == some [[1],[0]]
#guard matchAlts [eq] [other,tau] true == some [[],[0]]
#guard matchAlts [eq] [other,tau] false == none
#guard matchAlts [sep] [tau,tau] true == none

-- Only v is shared. The second alternative need not mention w, and the
-- two identical candidates for the last two claims retain checker order.
def withConstant : Alt := [(.var v,.pub "a"), (.var w,.pub "b")]
def single : Alt := [(.var v,.var u)]
#guard matchAlts [withConstant, single, single]
  [[(v,.pub "a"),(w,.pub "b")], [], []] false == some [[0],[2],[1]]
-- Apply the pre-substitution before selecting candidate rows.
#guard (((altCorr [] [eq, [(.var v,.pub "a"), (.var w,.pub "a")]] [(v,.var w)]
  [[(w,.pub "a")]]).run env).run {}).toOption.map Prod.fst == some [[1]]

#guard (factorAlt {} [] [(v,w)] [] eq []).isSome
#guard (factorAlt {} [] [(v,w)] [] sep []).isNone
end Aliases

-- A redundant branch must use its own log and compose the final renaming.
namespace Redundant
open Lean (Json toJson)
def entry (where_ : String) : Json := Json.mkObj [
  ("compared",toJson where_), ("renaming",toJson [["x","y"],["y","z"]])]
def rename : Json := Json.mkObj [
  ("ev",toJson "rename"), ("map",toJson [["a","x"],["b","y"],["c","m"]])]
def kept : List Json × Cont := ([], .node {method := "solve", log := [], cases := []})
def renamed := (redundantReplay? (entry "stepEnd") [rename] kept).bind fun p =>
  p.1.head?.bind fun r => (r.getObjVal? "map").toOption
#guard renamed == some (toJson [["a","y"],["b","z"],["c","m"]])
#guard (redundantReplay? (entry "refineEnd") [rename] kept).isNone
#guard (redundantReplay? (entry "stepEnd") [] kept).isNone
end Redundant

namespace ReplayChoices

-- A failed match may have consumed a name and referenced a source before
-- failing. A continuation in the same checker system must start fresh.
def attempt (choice : String) : BM (Option Nat) := do
  let n ← nextNum
  if choice == "ok" then return some n
  modify fun s => {s with extraRefs := 11 :: s.extraRefs}
  if choice == "skip" then return none
  bfail choice

def run (cs : List String) : Except String (Option Nat × List Nat × Nat) :=
  (((firstReplay cs attempt).run Aliases.env).run {next := 7, extraRefs := [3]}).map
    (fun (a,s) => (a,s.extraRefs,s.next))

#guard (run ["bad", "skip", "ok"]).toOption == some (some 7, [3], 8)
#guard (run ["ok", "bad"]).toOption == some (some 7, [3], 8)
#guard (run ["skip"]).toOption == some (none, [3], 7)
#guard match run ["first", "second"] with | .error "first" => true | _ => false

-- Both logged substitutions identify two distinct names in the same
-- checker system. Only one of the two logs has a usable continuation.
open Lean (Json toJson)
def variableJ (n : String) : Json :=
  Json.mkObj [("n",toJson n), ("s",toJson "msg"), ("i",toJson 0)]

def binding (a b : String) : Json :=
  Json.mkObj [("v", variableJ a), ("t", Json.mkObj [("v", variableJ b)])]

def arm (k : Nat) (cont : Cont) : UBr :=
  let us := [[binding "x" "a", binding "y" "b"], [binding "x" "b", binding "y" "a"]]
  let ev := Json.mkObj [("ev",toJson "eqs"), ("k",toJson k), ("unifiers",toJson us),
    ("chosen",toJson (us.getD k []))]
  {pre := [], ev := some ev, post := [], cont}

def collapsed (bs : List UBr) : Except String Bool := do
  let T : Theory := ⟨Signature.multisets, [], [], []⟩
  let v := Img.t (.var ⟨"v", .msg⟩)
  let ctx : Ctx := {corr := {m := .ofList [("x:msg",v), ("y:msg",v)]}}
  let proof := fork T ctx {} [({}, [])] bs none
  let (result,_) ← (proof.run (benvOf T false false)).run {}
  return result matches [.cert (.leaf _) _]

def dropped := arm 0 (.pruned "eqStore")
def kept := arm 1 (.caseEnd 0)
#guard (collapsed [dropped, kept]).toOption == some true
#guard (collapsed [kept, dropped]).toOption == some true
#guard (collapsed [dropped, arm 1 (.pruned "eqStore")]).toOption.isNone

end ReplayChoices

namespace GuardMatches

def T : Theory := ⟨Signature.pairing, [], [], []⟩
def env := benvOf T false false
def x : Var := ⟨"x", .msg⟩
def act (name : String) (t : TheoryTerm) (i : TimepointVar) : GAtom :=
  .action ⟨name, false, [t]⟩ i

-- The first A has the wrong value. B and C must share a timepoint.
def context (body : GF) : System :=
  let guards := [act "A" (.var x) "i", .less "i" "j", act "B" (.var x) "j", act "C" (.var x) "j"]
  { formulas := [.guarded .all [.msg x, .time "i", .time "j"] guards body,
                 .ato (act "A" (.pub "wrong") "u"), .ato (act "A" (.pub "v") "u"),
                 .ato (act "B" (.pub "v") "w"), .ato (act "C" (.pub "v") "w")],
    less := [("u","w")] }

def checks (Γ : System) : Bool :=
  let cert := (closeActions T env Γ).bind BTree.closedL |>.bind LCert.toCert
  cert.any fun c => checkS env.U T [] [] c Γ

def impossible : GF := .ato (.less "j" "i")
#guard checks (context impossible)
#guard checks (context (.conj [gtrue, impossible]))
#guard checks (context (.disj [gfalse, impossible]))
#guard !checks (context (.disj [impossible, gtrue]))
#guard !checks {context gfalse with less := []}
#guard !checks {context gfalse with formulas := (context gfalse).formulas.eraseIdx 2}
#guard !checks {context gfalse with formulas :=
    (context gfalse).formulas.dropLast ++ [.ato (act "C" (.pub "v") "u")]}

-- The ordered pair must remain reachable even when same-node combinations
-- would consume the search budget before the last action.
def aFact (t : TheoryTerm) : Tamarin.Semantics.Fact TheoryTerm := ⟨"A",false,[t]⟩

def crowded : System :=
  let y : Var := ⟨"y", .msg⟩
  let guards := [act "A" (.var x) "i", act "A" (.var y) "j"]
  let forbid : GF := .guarded .all [] [.eq (.var x) (.pub "last"), .less "i" "j"] gfalse
  let g := GF.guarded .all [.msg x, .msg y, .time "i", .time "j"] guards (.disj [forbid])
  let others := (List.range 31).map fun k => aFact (.pub (toString k))
  { nodes := [⟨"u", .fresh, [], others ++ [aFact (.pub "last")], []⟩,
              ⟨"w", .fresh, [], [aFact (.pub "v")], []⟩],
    formulas := [g], less := [("u","w")] }

def ordered (i j : TimepointVar) : Bool :=
  let c := (closeOrderedActions T env crowded i j).bind BTree.closedL |>.bind LCert.toCert
  c.any fun p => checkS env.U T [] [] p crowded

#guard ordered "u" "w" && ordered "w" "u"

-- Match a nested argument and a timepoint together. Neither a match at
-- another time nor a match on just the first argument suffices.
def joined (t : TheoryTerm) (i : TimepointVar) : System :=
  let y : Var := ⟨"y", .msg⟩
  let guards := [act "A" (pr (.var x) (.var y)) "i", act "B" (pr (.var y) (.var x)) "i"]
  let v := pr (.pub "l") (.pub "r")
  { formulas := [.guarded .all [.msg x, .msg y, .time "i"] guards gfalse,
                 .ato (act "A" (pr v (.pub "b")) "u"),
                 .ato (act "B" (pr (.pub "b") t) i)] }

#guard checks (joined (pr (.pub "l") (.pub "r")) "u")
#guard !checks (joined (pr (.pub "l") (.pub "r")) "w")
#guard !checks (joined (.pub "l") "u")

-- All candidates have the same visible bindings. The first has the
-- wrong sort, and the next two would be captured by inner quantifiers.
def witnesses : System :=
  let z : Var := ⟨"z", .fresh⟩
  let v : Var := ⟨"v", .fresh⟩
  let body := GF.conj [gfalse, .guarded .all [.msg v, .time "w"] [] gtrue]
  { formulas := [.guarded .all [.msg z, .time "i"] [act "A" (.var z) "i"] body,
                 .ato (act "A" (.pub "bad") "u"), .ato (act "A" (.var v) "u"),
                 .ato (act "A" (.var z) "w"), .ato (act "A" (.var z) "u")] }

#guard checks witnesses
#guard !checks {witnesses with formulas := witnesses.formulas.dropLast}

-- Only x occurs in the equality. Repeating the C search for every y
-- would exhaust the three-guard budget before reaching the last A.
def manyWitnesses : System :=
  let y : Var := ⟨"y", .msg⟩
  let guards := [act "A" (.var x) "u", act "B" (.var y) "u", act "C" (.pub "c") "u",
                 GAtom.eq (.var x) (.pub "31")]
  let facts := (List.range 32).flatMap fun k =>
    let t : TheoryTerm := .pub (toString k)
    [aFact t, ⟨"B", false, [t]⟩]
  { formulas := [.guarded .all [.msg x, .msg y] guards gfalse],
    nodes := [⟨"u", .fresh, [], ⟨"C", false, [.pub "c"]⟩ :: facts, []⟩] }

#guard checks manyWitnesses

-- The first source specializes A(x) to A(v) without closing the case.
-- The second must be applied directly to the original goal.
def peerRefs : Option (List Nat) := do
  let target : System := { formulas := [
    .ato (act "A" (.var x) "u"), .guarded .all [.time "j"] [act "B" (.pub "v") "j"] gfalse] }
  let bare : System := {iface := ⟨[.pub "v"], ["s"]⟩}
  let closed := {bare with formulas := [.ato (act "B" (.pub "v") "s")]}
  let tab := [bare,closed].zipIdx.map fun (Δ,k) =>
    let src : Source := ⟨.act, aFact (.var ⟨"y",.msg⟩), "s", [(Δ,0)]⟩
    (⟨k,k,src,[]⟩ : SrcEntry)
  let ctx : Ctx := {nodePruned := some [], tab}
  let .ok (some _, state) := (closePeerPower T ctx target (kuAct (.pub "p"))).run env |>.run {} | none
  return state.extraRefs

#guard peerRefs == some [1]

end GuardMatches

namespace VacuityTests
open Tamarin.DSL
set_option tamarin.corpusLemmas true
set_option linter.unusedVariables false

/-! `Vacuity`: an absent action decides a lemma of the theory; a claim about Tamarin's
    knowledge facts is refused, since no rule of the semantics logs them. -/
theory VacKU begin
rule Gen: [ Fr(~k) ] --[ Secret(~k) ]-> [ Out(~k) ]
lemma absent: "All #i. Nope() @ i ==> F"
lemma unreachable: exists-trace "Ex #i. Nope() @ i"
lemma present: "All k #i. Secret(k) @ i ==> F"
lemma secret_ku: "All k #i. Secret(k) @ i ==> not (Ex #j. KU(k) @ j)"
lemma reach_ku: exists-trace "Ex k #j. KU(k) @ j"
end
#end_spthy

section
open Tamarin.Cert Tamarin.Semantics

example : Holds FV PV VacKU.deep VacKU.absent.deep :=
  Vacuity.holds _ _ (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) rfl (by decide +kernel)
example : ¬ Holds FV PV VacKU.deep VacKU.unreachable.deep :=
  Vacuity.noTrace _ _ (by repeat (first | exact List.Mem.head _ | apply List.Mem.tail)) rfl (by decide +kernel)
#guard !Vacuity.holdsCheck VacKU.deep VacKU.present.deep.formula
-- the secret is sent in clear, and Tamarin refutes `secret_ku` and proves `reach_ku`
#guard !Vacuity.holdsCheck VacKU.deep VacKU.secret_ku.deep.formula
#guard !Vacuity.noTraceCheck VacKU.deep VacKU.reach_ku.deep.formula
-- neither is a lemma of the theory
#guard VacKU.deep.lemmas.map (·.name) == ["absent", "unreachable", "present"]
end

section

open Tamarin.Cert Tamarin.Semantics

example : TraceResult VacKU.deep VacKU.absent.deep .certified :=
  ⟨.head _, rfl, rfl, rfl, Vacuity.holds VacKU.deep VacKU.absent.deep (.head _) rfl (by decide +kernel)⟩
example : TraceResult VacKU.deep VacKU.unreachable.deep .noTrace :=
  ⟨.tail _ (.head _), rfl, rfl, rfl,
    Vacuity.noTrace VacKU.deep VacKU.unreachable.deep (.tail _ (.head _)) rfl (by decide +kernel)⟩

-- Even putting the unsupported lemma into a different theory cannot make it eligible.
example (T : Theory) (v : TraceVerdict) : ¬ TraceResult T VacKU.secret_ku.deep v :=
  fun r => Bool.false_ne_true r.actions
example (T : Theory) (v : TraceVerdict) : ¬ TraceResult T VacKU.reach_ku.deep v :=
  fun r => Bool.false_ne_true r.actions
example (T : Theory) : ¬ TraceResult T VacKU.absent.deep .noTrace :=
  fun r => Bool.false_ne_true r.quantifier
example (T : Theory) : ¬ TraceResult T VacKU.unreachable.deep .attack :=
  fun r => Bool.false_ne_true r.quantifier
example (L : Lemma) (v : TraceVerdict) :
    ¬ TraceResult { VacKU.deep with lemmas := [] } L v :=
  fun r => List.not_mem_nil r.member

end

section
open Tamarin.Cert Tamarin.Semantics
private def kd : Formula := .action ⟨"KD", false, []⟩ ⟨"i"⟩
example {T : Theory} {L : Lemma} {v : TraceVerdict}
    (h : L.formula = .not kd) : ¬ TraceResult T L v := by
  intro r
  have ha := r.actions
  rw [h] at ha
  exact Bool.false_ne_true ha
example {L : Lemma} {v : TraceVerdict} :
    ¬ TraceResult { VacKU.deep with restrictions := [kd] } L v :=
  fun r => Bool.false_ne_true r.restrictions
example {L : Lemma} {v : TraceVerdict} :
    ¬ TraceResult { VacKU.deep with restrictions := [VacKU.reach_ku.deep.formula] } L v :=
  fun r => Bool.false_ne_true r.restrictions
end

end VacuityTests

section
set_option tamarin.corpusLemmas true
set_option tamarin.graphData true
open Tamarin.DSL

theory RestrictedKnowledge begin
restriction hidden: "All #i. KU('a') @ i ==> F"
lemma visible: exists-trace "Ex #i. K('a') @ i"
end
#end_spthy

open Tamarin.Cert Tamarin.Semantics
example : RestrictedKnowledge.deep.restrictions = [RestrictedKnowledge.hidden.deep] := rfl
#guard RestrictedKnowledge.deep.lemmas.map (·.name) == ["visible"]
#guard !RestrictedKnowledge.deep.redundantKU
example {v : TraceVerdict} :
    ¬ TraceResult RestrictedKnowledge.deep RestrictedKnowledge.visible.deep v :=
  fun r => Bool.false_ne_true r.restrictions
run_cmd do
  let env ← Lean.getEnv
  if env.contains `CertSoundness.RestrictedKnowledge.visible then
    throwError "a graph restriction must not generate an ordinary trace proposition"
end

namespace GraphOrder
open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.NormalForm

-- Only the order is under test. These conclusion lists are not assumed
-- to be valid applications of deduction rules.
private def ordered (op : String) (xs : List (Msg Nat Nat)) (badIndex := false) : Bool :=
  let dg : DGraph Nat Nat := ⟨xs.map (fun x => ⟨.pubConstr, [], [], [⟨"KU", true, [x]⟩]⟩), []⟩
  checkACOrder op dg fun t =>
    if badIndex then some 0
    else xs.findIdx? fun x => decide ((unfoldAC op x).Perm (unfoldAC op t))

private def orderTests (op : String) : Bool :=
  let a : Msg Nat Nat := .pub 0
  let b : Msg Nat Nat := .pub 1
  let c : Msg Nat Nat := .pub 2
  let f := fun (x y : Msg Nat Nat) => (.app op [x, y] : Msg Nat Nat)
  let ab := f a b
  let ac := f c a
  let bc := f b c
  let abc := f ab c
  let ok := [a,b,c,ab,bc,ac,abc]
  ordered op ok && !(ordered op ok true) &&
    !(ordered op [a,b,c,ab,bc,abc]) && !(ordered op [a,b,c,ab,bc,abc,ac]) &&
    ordered op [a,b,ab,f a a,f ab a] && !(ordered op [a,b,ab,f ab a])

#guard orderTests "union"
#guard orderTests "mult"
end GraphOrder

end CertSoundness
