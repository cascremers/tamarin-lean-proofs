/-
  Tests of the Boolean checks of formulas (`formBool`, which the replay uses) on concrete
  traces: the examples of the critical review of 27 November 2026 (design document §14).
  Each check must agree with the truth of the generated proposition on the trace.
-/
import TamarinDyLean.ProofFixture

#tamarin_proof_fixture

theory EvaluatorChecks begin
builtins: multiset
functions: h/1
rule EmitAC: [] -[ A("a" + "b" + "c") ]-> []
rule EmitPub: [] -[ Mark("a") ]-> []
rule EmitPers: [] -[ !P("a") ]-> []
restriction banAC:  All x #i. A(x + "c") @ i ==> ⊥
restriction banP:  All x #i. P(x) @ i ==> ⊥
lemma eqPattern: exists-trace  Ex x. h(x) = h("a")
lemma acPattern: exists-trace  Ex x #i. A(x + "c") @ i
lemma nestedUnion: exists-trace  Ex x y #i. A(h(h(x) + y)) @ i
lemma remainderFirst: exists-trace  Ex rest x #i. A(h(x) + rest) @ i
lemma repeated: exists-trace  Ex x y #i. A(h(x) + h(x) + y) @ i
lemma byEquality: exists-trace  Ex x y. h(x) + y = h("a") + "b"
lemma restLeft: exists-trace Ex x #i. A((x + "a") + "b") @ i
lemma restRight: exists-trace Ex x #i. A(x + ("a" + "b")) @ i
lemma restMiddle: exists-trace Ex x #i. A(("a" + x) + "b") @ i
lemma restLast: exists-trace Ex x #i. A(("a" + "b") + x) @ i
lemma restMixed: exists-trace Ex x y #i. A((x + "a") + h(y)) @ i
lemma restRepeated: exists-trace Ex x #i. A(("a" + x) + "a") @ i
lemma freshSort: exists-trace  Ex ~x #i. Mark(~x) @ i
lemma persistent: exists-trace  Ex #i. !P("a") @ i
end

namespace EvaluatorChecks.Tests

open DY Tamarin

def s0 : ExecTrace := Trace.empty
/-- One step of `EmitAC`: `A('a' + 'b' + 'c')`. -/
def sAC : ExecTrace := runStep transition s0 ⟨.rule ⟨0, by decide⟩, ((⟨⟩ : EmitAC.Vars), [])⟩
/-- One step of `EmitPub`: `Mark('a')`. -/
def sPub : ExecTrace := runStep transition s0 ⟨.rule ⟨1, by decide⟩, ((⟨⟩ : EmitPub.Vars), [])⟩
/-- One step of `EmitPers`: `!P('a')`. -/
def sPers : ExecTrace := runStep transition s0 ⟨.rule ⟨2, by decide⟩, ((⟨⟩ : EmitPers.Vars), [])⟩

-- `Ex x. h(x) = h('a')` holds on every trace (`x = 'a'`): neither side is a variable.
#guard eqPattern.check s0
-- Matching modulo AC: `x = 'a' + 'b'`, a sub-multiset of the action's union.
#guard acPattern.check sAC
-- The other polarity: the restriction forbids the action of `sAC`.
#guard !(banAC.check sAC)
-- `~x` ranges over fresh values; `'a'` is public.
#guard !(freshSort.check sPub)
-- `!P` and `P` are different actions: `banP` does not forbid `!P('a')`.
#guard banP.check sPers
#guard persistent.check sPers

-- The proof-producing evaluator subtracts known summands with multiplicity.
open TamarinDyLean Tamarin.Semantics

private def onUnion (xs : List Bytes) (φ : Formula) : Option Bool :=
  ev sig [(0, .user ⟨"A", false, [mkUnion xs]⟩)] (fun _ => dflt) (fun _ => 0) φ

#guard onUnion [pub "c", pub "a"] acPattern.deep.formula == some true
#guard onUnion [pub "c", pub "a"] banAC.deep == some false
#guard onUnion [pub "c", pub "c"] acPattern.deep.formula == some true
#guard onUnion [pub "a", pub "b", pub "c"] acPattern.deep.formula == some true
#guard onUnion [pub "a", pub "b", pub "c"] banAC.deep == some false
#guard onUnion [pub "a", pub "b"] acPattern.deep.formula == some false
#guard onUnion [pub "a", pub "b"] banAC.deep == some true

private def tag (b : Bytes) := node "h" [b]

-- Project through a free constructor on either side of the union.
-- A singleton cannot leave a nonempty remainder.
#guard onUnion [tag (mkUnion [pub "b", tag (pub "a")])] nestedUnion.deep.formula == some true
#guard onUnion [tag (tag (pub "a"))] nestedUnion.deep.formula == some false
#guard onUnion [pub "a", pub "b", tag (pub "c")] remainderFirst.deep.formula == some true
#guard onUnion [tag (pub "c")] remainderFirst.deep.formula == some false
#guard onUnion [tag (pub "a"), pub "b", tag (pub "a")] repeated.deep.formula == some true
#guard onUnion [tag (pub "a"), pub "b", tag (pub "c")] repeated.deep.formula == some false
#guard onUnion [] byEquality.deep.formula == some true

-- Association and permutation of the known summands preserve the answer.
#guard [restLeft.deep.formula, restRight.deep.formula, restMiddle.deep.formula, restLast.deep.formula].all fun φ =>
  onUnion [pub "a", pub "b", pub "c", pub "d"] φ == some true &&
  onUnion [pub "a", pub "c", pub "d"] φ == some false &&
  onUnion [pub "a", pub "b"] φ == some false
#guard onUnion [pub "a", pub "c", tag (pub "b"), pub "d"] restMixed.deep.formula == some true
#guard onUnion [pub "a", pub "c", pub "d"] restMixed.deep.formula == some false
#guard onUnion [pub "a", pub "a", pub "b", pub "c"] restRepeated.deep.formula == some true
#guard onUnion [pub "a", pub "b", pub "c"] restRepeated.deep.formula == some false

private def two (x y : Var) : Formula :=
  .ex (.msg x) (.ex (.msg y) (.ex (.time ⟨"i"⟩)
    (.action ⟨"A", false, [.app "union" [.var x, .var y]]⟩ ⟨"i"⟩)))

#guard onUnion [pub "a", pub "b"] (two ⟨"x", .msg⟩ ⟨"y", .msg⟩) == some true
-- Two unknown summands need not be single elements. Failure to find an
-- instance cannot exclude all splits, even after checking the sorts.
#guard onUnion [pub "a", pub "b"] (two ⟨"x", .fresh⟩ ⟨"y", .msg⟩) == none
#guard onUnion [node "bad" [], pub "b"] (two ⟨"x", .msg⟩ ⟨"y", .msg⟩) == none

-- An alias may precede the variable that determines its value. The
-- equality and the user action must both be conjuncts of this block.
private def aliasGuard (rev : Bool) : Formula :=
  let s : TheoryTerm := .var ⟨"s", .msg⟩
  let t : TheoryTerm := .app "h" [.var ⟨"y", .msg⟩]
  let action := Formula.action ⟨"A", false, [t]⟩ ⟨"i"⟩
  .and action (if rev then .eq t s else .eq s t)

private def aliasEx (rev : Bool) : Formula :=
  .ex (.msg ⟨"s", .msg⟩) (.ex (.msg ⟨"y", .msg⟩) (.ex (.time ⟨"i"⟩) (aliasGuard rev)))

private def aliasAll : Formula :=
  .all (.msg ⟨"s", .msg⟩) (.all (.msg ⟨"y", .msg⟩)
    (.all (.time ⟨"i"⟩) (.imp (aliasGuard false) .false)))

private def onAlias (args : List Bytes) (φ : Formula) : Option Bool :=
  ev sig [(0, .user ⟨"A", false, args⟩)] (fun _ => dflt) (fun _ => 0) φ

#guard onAlias [node "h" [pub "a"]] (aliasEx false) == some true
#guard onAlias [node "h" [pub "a"]] (aliasEx true) == some true
#guard onAlias [node "h" [pub "a"]] aliasAll == some false
#guard onAlias [pub "a"] (aliasEx false) == some false
#guard onAlias [pub "a"] aliasAll == some true
#guard onAlias [pub "a"] (.ex (.msg ⟨"s", .msg⟩) (.ex (.msg ⟨"y", .msg⟩)
  (.eq (.var ⟨"s", .msg⟩) (.app "h" [.var ⟨"y", .msg⟩])))) == none

-- A shadowed binder or a disjunction cannot supply both guards.
#guard onAlias [] (.ex (.msg ⟨"s", .msg⟩) (aliasEx false)) == none
#guard onAlias [] (.ex (.msg ⟨"s", .msg⟩)
    (.or (aliasGuard false) .false)) == none
#guard aliasAction [(0, .user ⟨"A", false, [pub "a", pub "b"]⟩)]
    (.var ⟨"y", .msg⟩) (.action ⟨"A", false, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ ⟨"i"⟩)
    == some [pub "b"]

-- A path through the arguments witnesses a strict subterm, including
-- through a destructor on which no rewrite applies.
private def pairAB := node "pair" [pub "a", pub "b"]
private def nested := node "h" [pairAB]

#guard evalSubterm sig (pub "a") pairAB == some true
#guard evalSubterm sig (pub "a") (node "fst" [pub "a"]) == some true
#guard evalSubterm sig (pub "b") nested == some true
#guard evalSubterm { sig with nat := true, dh := true } (pub "a") nested == some true
#guard !belowArg (pub "a") 1 nested
#guard evalSubterm sig (pub "a") (pub "b") == some false
#guard evalSubterm sig (pub "a") (pub "a") == some false
#guard evalSubterm { sig with nat := true } (pub "a") (pub "b") == some false
#guard evalSubterm { sig with nat := true } (natVal 1) (natVal 2) == some true
-- Exclusion requires a complete descent, with no subsums or nested numerals.
#guard evalSubterm sig pairAB pairAB == some false
#guard evalSubterm sig (pub "c") nested == some false
#guard !excludesArg (pub "c") 1 nested
#guard evalSubterm { sig with nat := true } (natVal 1) (node "h" [natVal 2]) == none
#guard evalSubterm sig (mkUnion [pub "a", pub "b"]) (mkUnion [pub "a", pub "b", pub "c"]) == none

end EvaluatorChecks.Tests
