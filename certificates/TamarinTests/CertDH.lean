/-
  Diffie-Hellman's deduction `NDSpec.dh` (`Cert/DH/Spec.lean`, `Cert/DH/Table.lean`) and the
  factor-restriction check (`Cert/DH/Factor.lean`), evaluated on small inputs, and the whole
  chain of a certified lemma of a small theory with Diffie-Hellman (`Evidence.of_dh`,
  `Cert/Algebra/Main.lean`; the section "The whole chain" below).

  The rules of the check's tests are those of Tamarin's regression theory
  `regression/trace/soundness-dh-products-outside-exponents.spthy` (`StoreProduct`: a product in
  a conclusion, rejected) and the usual shapes of DH protocol rules and their variants
  (accepted), and a rule that reveals an exponent (rejected: not factor-restricted).
-/
import TamarinCertCore.DH.Factor
import TamarinCertCore.DH.Spec
import TamarinCertCore.DH.Interfaces
import TamarinCert.Builder
import TamarinCert.Algebra.Main
import TamarinCert.Algebra.Literal

set_option autoImplicit false

namespace CertDH

open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.DH

private def ms (n : String) : TheoryTerm := .var ⟨n, .msg⟩
private def fr (n : String) : TheoryTerm := .var ⟨n, .fresh⟩
private def fact (n : String) (ts : List TheoryTerm) : Tamarin.Semantics.Fact TheoryTerm := ⟨n, false, ts⟩
private def mul (a b : TheoryTerm) : TheoryTerm := .app "mult" [a, b]
local instance : Coe String TimepointVar := ⟨fun s => ⟨s⟩⟩

-- the table: 51 rules, 46 of them destruction rules, added for a signature with DH only
#guard dhTable.length == 51
#guard (dhRules Signature.diffieHellman).length == 46
#guard (dhRules Signature.pairing).length == 0
#guard dhCtorOnly Signature.diffieHellman == ["mult", "inv"]
-- the fragment `SigDH` (`sigDHB`, `SigDH.of_check`) holds of Diffie-Hellman's signatures
#guard sigDHB Signature.diffieHellman
#guard sigDHB (Signature.diffieHellman.merge Signature.pairing)
#guard sigDHB (Signature.diffieHellman.merge Signature.symmetricEncryption)
#guard !sigDHB Signature.pairing
#guard (NDSpec.dh.ctorOnly Signature.diffieHellman).contains "inv"
-- the table's constructions are `ndRules`' own (same references, as many premises)
#guard (dhTable.take 5).all fun r => (ndRules Signature.diffieHellman).any fun r' =>
  r'.ref == r.ref && r'.rule.premises.length == r.rule.premises.length
#guard dhNoEdge (.destr "_exp") (.destr "_exp") && !dhNoEdge (.destr "_exp") (.destr "_inv")

-- Stated equations still have to avoid DH symbols even for proper subterms.
private def powerResult : Signature :=
  let u : EquationTerm := .app "exp" [.var 0, .var 1]
  Signature.diffieHellman.merge
    { funs := [⟨"take", 1, false⟩, ⟨"wrap", 1, false⟩]
      rules := [⟨.app "take" [.app "wrap" [u]], u⟩] }
#guard powerResult.subtermConvergent && sigCertBOk { powerResult with dh := false }
#guard !sigDHB powerResult

/-- `StoreProduct: [ In(x), In(y) ] --> [ Stored(x*y) ]`. -/
def storeProduct : Rule := ⟨"StoreProduct", [fact "In" [ms "x"], fact "In" [ms "y"]], [],
  [fact "Stored" [mul (ms "x") (ms "y")]]⟩
/-- `[ In(X), Fr(~k) ] --> [ Out(X^~k) ]`. -/
def respond : Rule := ⟨"R", [fact "In" [ms "X"], fact "Fr" [fr "k"]], [],
  [fact "Out" [ex (ms "X") (fr "k")]]⟩
/-- Its variant for `X = x1^x2`: `[ In(x1^x2), Fr(~k) ] --> [ Out(x1^(x2*~k)) ]`. -/
def respondV : Rule := ⟨"R", [fact "In" [ex (ms "x1") (ms "x2")], fact "Fr" [fr "k"]], [],
  [fact "Out" [ex (ms "x1") (mul (ms "x2") (fr "k"))]]⟩
/-- `[ In('g'^x) ] --> [ Out(x) ]`: the exponent becomes accessible. -/
def reveal : Rule := ⟨"Reveal", [fact "In" [ex (.pub "g") (ms "x")]], [], [fact "Out" [ms "x"]]⟩
/-- `[ Fr(~k) ] --> [ Out(<'g'^~k, inv(~k)>) ]`: names only. -/
def start : Rule := ⟨"Start", [fact "Fr" [fr "k"]], [],
  [fact "Out" [.app "pair" [ex (.pub "g") (fr "k"), .app "inv" [fr "k"]]]]⟩

#guard !storeProduct.factorRestrictedB
#guard respond.factorRestrictedB && respondV.factorRestrictedB && start.factorRestrictedB
#guard !reveal.factorRestrictedB
#guard factorRestricted [respond, respondV, start] && !factorRestricted [respond, storeProduct]

/-! ## Chains with Diffie-Hellman: forbidden edges and hidden exponents -/

/-- A theory with Diffie-Hellman and no rules of its own. -/
def dhT : Theory := { sig := Signature.diffieHellman, rules := [], restrictions := [], lemmas := [] }

-- A session identifier can contain a normal DH power without occurring
-- as a whole in a node. Witnessing the arguments of a power is insufficient.
private def pairDH := { dhT with sig := Signature.diffieHellman.merge Signature.pairing }
private def power := ex (.pub "g") (fr "k")
private def sid := Term.app "pair" [ms "peer", Term.app "pair" [power, ms "role"]]
private def seenPower : System :=
  { nodes := [⟨"n", .proto "Start", [], [], [fact "Out" [power]]⟩] }

#guard normalTerm pairDH seenPower sid
#guard !normalTerm pairDH {} sid
#guard !normalTerm pairDH seenPower (ex power (fr "k"))
#guard !normalTerm pairDH seenPower (.app "undeclared" [power])

section
open Tamarin.Cert.Algebra

-- No rule provides Sid. Closing that goal still requires its arguments
-- to be normal. Start witnesses a power inside its output pair.
private def withStart := { pairDH with rules := [start] }
private def startNodes : List Node :=
  [⟨"n", .proto "Start", start.premises, start.actions, start.conclusions⟩]
private def checkSid (nodes : List Node) (t : TheoryTerm) :=
  let a := fact "Sid" [ms "p", t]
  actionStep (hybridUnifier withStart.sig) withStart (dgRules .dh withStart) a "a" []
    { nodes, formulas := [.ato (.action a "a")] }

#guard (checkSid startNodes sid).map List.length == some 0
#guard (checkSid [] sid).isNone
#guard (checkSid startNodes (.app "pair" [power, ex power (fr "k")])).isNone
#guard (checkSid startNodes (.app "pair" [power, power])).map List.length == some 0

end

section
open Tamarin.Cert.Builder

-- Four sources share two predecessors. Count each predecessor once so
-- the traversal budget covers every sibling.
private def sharedSources : SrcCache :=
  let goal := fact "In" [ms "x"]
  let ids := Array.range 7
  { ents := ids.map fun i => ⟨i, i, ⟨.prem, goal, "i", []⟩, []⟩
    ds := ids.map fun _ => { kind := .prem, fact := goal, tp := "i", trees := [] }
    pos := ids.foldl (fun m i => m.insert i i) {}
    refs := #[[], [], [0, 1], [0, 1], [0, 1], [0, 1], [2, 3, 4, 5]] }

#guard ((sharedSources.tableFor [6]).toOption.map fun (es, ps) =>
  (es.map (·.id), ps)) == some ([0, 1, 2, 3, 4, 5, 6], Array.range 7)
#guard ((sharedSources.tableFor [5, 5]).toOption.map fun (es, _) =>
  es.map fun e => (e.id, e.idx)) == some [(0, 0), (1, 1), (5, 2)]
#guard ({ sharedSources with refs := sharedSources.refs.set! 5 [8] }.tableFor [6]).toOption.isNone
#guard ({ sharedSources with pos := sharedSources.pos.insert 6 5 }.tableFor [6]).toOption.isNone
#guard ({ sharedSources with ds := sharedSources.ds.pop }.tableFor [6]).toOption.isNone

-- Select [0, 1, 5, 6]. The lemma uses local source 3 and its last
-- source uses cache position 5. Exactly one of these needs translating.
private def sourceIndexes (shared : Bool) : Option (Nat × Nat × Nat) := do
  let step (i : Nat) := Step.source { src := i, fact := fact "In" [ms "x"], node := "i", μ := [], rens := [] }
  let c := { sharedSources with
    refs := sharedSources.refs.set! 6 [5]
    ds := sharedSources.ds.modify 6 (fun d => { d with trees := [.step (step 5) []] }) }
  let (_, ps) ← (c.tableFor [6]).toOption
  let (ds, t) := c.certificates ps shared (.step (.base (.sameAs (step 3) [])) [])
  let .step (.base (.sameAs (.source a) _)) _ := t | none
  let [.step (.source b) _] := (← ds.getLast?).trees | none
  pure (ds.length, a.src, b.src)

#guard sourceIndexes true == some (7, 6, 5)
#guard sourceIndexes false == some (4, 3, 2)

-- An eliminated message variable may have become a fresh name. Never guess
-- between two instances, change a live variable or split a repeated binding.
private def know (t : TheoryTerm) := fact "K" [t]
private def knows (t : TheoryTerm) := GF.ato (.action (know t) "i")
private def known : System := { formulas := [knows (fr "n")] }

#guard actionInstance? known "i" (know (ms "x")) == some (know (fr "n"))
#guard (actionInstance? known "j" (know (ms "x"))).isNone
#guard (actionInstance? { known with iface := { tms := [ms "x"] } } "i" (know (ms "x"))).isNone
#guard (actionInstance? { formulas := [knows (fr "n"), knows (fr "m")] } "i" (know (ms "x"))).isNone
#guard (actionInstance? { formulas := [knows (mul (fr "n") (fr "m"))] } "i"
  (know (mul (ms "x") (ms "x")))).isNone

-- A late comparison cannot justify identifying distinct systems at the fork.
-- Only the closing hint is borrowed. An open branch must still fail.
private def replayClosing (Γ : System) : Except String Bool := do
  let entry := Lean.Json.mkObj [("compared", .str "stepEnd")]
  let last := Lean.Json.mkObj [("ev", .str "contradiction"), ("method", .str "from formulas")]
  let some log := closingLog? entry [] [.null, last] | throw "missing contradiction"
  let (tree, _) ← replay dhT {} Γ [(log, .pruned "redundant" entry)] (benvOf dhT false false) {}
  pure (tree matches .step (.base (.disj (.disj []))) [])

#guard (replayClosing { formulas := [gfalse] }).toOption == some true
#guard (replayClosing {}).toOption == none

private def endEntry := Lean.Json.mkObj [("compared", .str "stepEnd"), ("renaming", .arr #[])]
private def liveChild : Cont := .node { method := "solve", log := [], cases := [] }
-- Replaying a live continuation uses only the omitted branch's log. An
-- earlier comparison or a nonidentity map cannot use the continuation.
#guard match redundantReplay? endEntry [.str "own"] ([.str "sibling"], liveChild) with
  | some ([.str "own"], .node _) => true
  | _ => false
#guard (redundantReplay? (endEntry.setObjVal! "compared" (.str "refineEnd")) [] ([], liveChild)).isNone
#guard (redundantReplay? (endEntry.setObjVal! "renaming" (.arr #[.null])) [] ([], liveChild)).isNone
#guard (redundantReplay? endEntry [] ([], .pruned "redundant")).isNone

private def mergeEq (sort : String) : Lean.Json :=
  let v := Lean.Json.mkObj [("n", .str "u"), ("s", .str sort), ("i", .num 0)]
  Lean.Json.mkObj [("ev", .str "eqs"), ("free", .arr #[Lean.Json.mkObj [("v", v)]])]

#guard mergeUnifies (mergeEq "fresh")
#guard !mergeUnifies (mergeEq "node")
#guard mergeUnifies ((mergeEq "node").setObjVal! "armDisj" (.num 0))
#guard !mergeUnifies ((mergeEq "msg").setObjVal! "later" (.num 0))
#guard !mergeUnifies ((mergeEq "msg").setObjVal! "dead" (.bool true))

open Lean (Json)

private def exportVar (n s : String) := Json.mkObj [("n", .str n), ("s", .str s), ("i", .num 0)]

-- Elimination is by full domain variable, even in pruned logs. Keep
-- identities of other sorts and pairs whose target was eliminated.
#guard Id.run do
  let x := exportVar "x" "msg"
  let u := exportVar "x" "fresh"
  let y := exportVar "y" "msg"
  let pairs := Json.arr #[.arr #[x, y], .arr #[u, u], .arr #[y, x]]
  let e := Json.mkObj [("ev", .str "rename"), ("eliminated", .arr #[x, x]), ("map", pairs)]
  let p := Json.mkObj [("why", .str "eqStore"), ("log", .arr #[e])]
  let .ok ((_, [r]), _) := decPruned p (benvOf dhT false false) {} | return false
  return (r.getObjVal? "map").toOption == some (.arr #[.arr #[u, u], .arr #[y, x]])

-- Two successful merges must precede the clash, in the order of the log.
private def mergeSequence (last : String) : Except String Bool := do
  let node (i r : String) : Node := ⟨⟨i⟩, .proto r, [], [], []⟩
  let Γ : System := { nodes := [node "i" "P", node "i" "P", node "j" "Q", node "j" "Q",
                                node "k" "R", node "k" last] }
  let ids := #["i", "j", "k"]
  let m := ids.foldl (fun (m : Std.HashMap String Img) i => m.insert (i ++ ":node") (.n ⟨i⟩)) {}
  let e := Json.mkObj [("ev", .str "nodeMerge"), ("ids", .arr (ids.map (exportVar · "node")))]
  let (tree, _) ← replay dhT { corr := { m } } Γ [([e], .pruned "eqStore")] (benvOf dhT false false) {}
  let .step (.base (.nodeUnify i)) [.step (.base (.nodeUnify j)) [.step (.base (.nodeUnify k)) []]] := tree
    | return false
  return #[i.name, j.name, k.name] == ids

#guard (mergeSequence "S").toOption == some true
#guard (mergeSequence "R").toOption != some true

-- A log may inherit a substitution domain. The resulting domain contains
-- each surviving variable once, sorted by its complete JSON including sort.
#guard Id.run do
  let x := exportVar "x" "msg"
  let u := exportVar "x" "fresh"
  let y := exportVar "y" "msg"
  let z := exportVar "z" "node"
  let (_, first) := substDelta {} (Json.mkObj [("add", .arr #[z, x, y])])
  let (_, last) := substDelta (domOf #[first]) (Json.mkObj [("add", .arr #[u, x]), ("del", .arr #[y])])
  return (domOf #[last]).toList.map (·.2) == [u, x, z] && (domOf #[first]).toList.map (·.2) == [x, y, z]

private def droppedSplit (name : String) (ren : Array Json) : Bool :=
  let kept := Cont.node { name := "case_1", method := "solve", log := [], cases := [] }
  let entry := Json.mkObj [("keep", .str name), ("compared", .str "stepEnd"), ("renaming", .arr ren)]
  match splitReplay? [([.str "sibling"], kept)] [.str "own"] (.pruned "redundant" entry) with
  | some ([.str "own"], .node n) => n.name == "case_1"
  | _ => false

#guard droppedSplit "case_1" #[]
#guard !droppedSplit "other" #[]
#guard !droppedSplit "case_1" #[.null]

-- An order between existing KU actions needs evidence even if the log
-- says "adversary". A regrouping consumes each operand at most once.
private def replayPartOrder (last : String) : Except String Bool := do
  let T := { dhT with sig := dhT.sig.merge Signature.multisets }
  let union := fun (a b : TheoryTerm) => (.app "union" [a, b] : TheoryTerm)
  let part := union (.pub "a") (.pub last)
  let whole := union (union (.pub "a") (.pub "b")) (.pub "c")
  let Γ : System := { formulas := [.ato (.action (kuAct part) "i"), .ato (.action (kuAct whole) "j")] }
  let m := (({} : Std.HashMap String Img).insert "i:node" (.n "i")).insert "j:node" (.n "j")
  let ctx : Ctx := { corr := { m } }
  let e := Json.mkObj [("ev", .str "less"), ("i", exportVar "i" "node"),
    ("j", exportVar "j" "node"), ("why", .str "adversary")]
  let (tree, _) ← replay T ctx Γ [([e], .caseEnd 0)] (benvOf T false false) {}
  pure (tree matches .step (.base (.pairKU ..)) [.step (.base (.merge ..)) _])

#guard (replayPartOrder "c").toOption == some true
#guard (replayPartOrder "a").toOption == some false

-- The KD conclusions agree, so the two premises must unify. This makes x
-- public and refutes the pending alternative x = ~n. A listing of the
-- pending disjunction may precede the selection of the unifier.
private def replayKDMerge (listed dead named : Bool) : Except String Bool := do
  let node := fun (i : TimepointVar) t =>
    (⟨i, .destr "_exp", [kdFact t], [], [kdFact (.pub "out")]⟩ : Node)
  let Γ : System := { nodes := [node "i" (ms "x"), node "j" (.pub "c")],
                      disjs := [⟨3, [[(ms "x", fr "n")]]⟩] }
  let m := (({} : Std.HashMap String Img).insert "i:node" (.n "i")).insert "j:node" (.n "j")
  let ctx : Ctx := { corr := { m := m.insert "x:msg" (.t (ms "x")) },
                     disjs := [{ tid := 7, ref := .pending 3, alts := [[0]] }] }
  let merge := Json.mkObj [("ev", .str "merge"), ("keep", exportVar "i" "node"),
    ("remove", .arr #[exportVar "j" "node"]), ("why", .str "kd")]
  let listing := Json.mkObj [("ev", .str "eqDisj"),
    ("conj", .arr #[Json.mkObj [("id", .num 7), ("from", .arr #[.num 0])]])]
  let bind := Json.mkObj [("v", exportVar "x" "msg"), ("t", Json.mkObj [("c", .str "c"), ("t", .str "pub")])]
  let eqs := Json.mkObj ([("ev", .str "eqs"), ("k", .num 0), ("free", .arr #[bind]),
    ("unifiers", .arr #[.arr #[]])] ++ (if dead then [("dead", .bool true)] else []) ++
    (if named then [("disj", .num 7)] else []))
  let apply := Json.mkObj [("ev", .str "eqSimp"), ("rule", .str "apply"), ("id", .num 7),
    ("from", .arr #[]), ("dropped", .arr #[Json.mkObj [("why", .str "noUnifier"), ("k", .num 0)]])]
  let empty := Json.mkObj [("ev", .str "eqSimp"), ("rule", .str "emptyDisj"), ("id", .num 7)]
  let log := [merge] ++ (if listed then [listing] else []) ++ [eqs, apply, empty]
  let (tree, _) ← replay dhT ctx Γ [(log, .pruned "eqStore")] (benvOf dhT false false) {}
  pure (tree matches .step (.base (.merge ..)) [.step (.base (.nodeUnify ..)) _])

#guard (replayKDMerge true false false).toOption == some true
#guard (replayKDMerge false true false).toOption == some true
#guard (replayKDMerge false true true).toOption == some true

private def replayCycle (edges : List (TimepointVar × TimepointVar)) : Except String Bool := do
  let i := Lean.Json.mkObj [("v", Lean.Json.mkObj [("n", .str "i"), ("s", .str "node"), ("i", .num 0)])]
  let g := Lean.Json.mkObj [("ato", Lean.Json.mkObj [("less", .arr #[i, i])])]
  let e := Lean.Json.mkObj [("ev", .str "evalAtoms"), ("f", g),
    ("f2", Lean.Json.mkObj [("disj", .arr #[])])]
  let Γ : System := { formulas := [.ato (.less "i" "i")], less := edges }
  let ctx : Ctx := { corr := { m := ({} : Std.HashMap String Img).insert "i:node" (.n "i") } }
  let (tree, _) ← replay dhT ctx Γ [([e], .pruned "eqStore")] (benvOf dhT false false) {}
  pure (tree matches .step (.base (.cyclic _)) [])

#guard (replayCycle [("i", "j"), ("j", "i")]).toOption == some true
#guard (replayCycle [("i", "j")]).toOption != some true

-- A stale evaluation says that the order is false. A trace action strictly
-- after the induction's last node lets the checker refute the branch.
private def replayAfterLast (induction action : Bool) : Except String Bool := do
  let v (n : String) := Json.mkObj [("v", exportVar n "node")]
  let g := Json.mkObj [("ato", Json.mkObj [("less", .arr #[v "i", v "j"])])]
  let e := Json.mkObj [("ev", .str "evalAtoms"), ("f", g), ("f2", Json.mkObj [("disj", .arr #[])])]
  let fs : List GF := if action then [.ato (.action (fact "A" []) "j")] else []
  let Γ : System := { formulas := .ato (.less "i" "j") :: fs, less := [("i", "j")],
                      iface := { tps := ["i"] } }
  let m := (({} : Std.HashMap String Img).insert "i:node" (.n "i")).insert "j:node" (.n "j")
  let ctx : Ctx := { corr := { m := if induction then m.insert lastKey (.n "i") else m } }
  let (tree, _) ← replay dhT ctx Γ [([e], .pruned "eqStore")] (benvOf dhT false false) {}
  pure (tree matches .step (.afterLast _) [])

#guard (replayAfterLast true true).toOption == some true
#guard (replayAfterLast false true).toOption != some true
#guard (replayAfterLast true false).toOption != some true

-- Only the matching node's KU positions should move, and only when
-- reversing the tail actually recovers a checker rule.
private def alignKU (swap : Bool) (row : Option Nat) (k : Nat)
    (first := false) (nested := false) : Except String (List Nat) := do
  let a := [kuFact (.pub "a")]
  let start := [kdFact (.pub "m")] ++ (if first then [] else a)
  let tail := (if first then a else []) ++ [kuFact (.pub "b"), kuFact (.pub "c")]
  let rest := if nested then [kuFact (.pub "d")] else []
  let out := [kdFact (.pub "p")]
  let nr : NRule := ⟨.destr "_0_decode", ⟨"decode", start ++ tail ++ rest, [], out⟩⟩
  let r : TRule := {
    name := "decode", kind := "destr:0_decode", row
    premises := start ++ (if swap then tail.reverse else tail) ++ rest, actions := [], conclusions := out }
  let ev (id : String) (i : Nat) := Json.mkObj [("ev", .str "exploitKU"),
    ("id", .str id), ("prem", Lean.toJson i)]
  let b := benvOf dhT false false
  let test : BM (List Nat) := do
    let (aligned, es) ← alignDestructor dhT r (.str "i") [ev "i" 1, ev "i" k, ev "j" 2]
    if row.isNone && aligned.premises != nr.rule.premises then bfail "premise order"
    es.mapM (jnat · "prem")
  let (is, _) ← test { b with tabs := { b.tabs with rs := [nr] } } {}
  pure is

#guard (alignKU true none 2).toOption == some [1,3,2]
#guard (alignKU false none 2).toOption == some [1,2,2]
#guard (alignKU true (some 0) 2).toOption == some [1,2,2]
#guard (alignKU true none 4).toOption == none
#guard (alignKU true none 3 true).toOption == some [3,1,2]
#guard (alignKU true none 4 true true).toOption == some [3,4,2]

-- Both disjuncts must contradict the known order. A satisfiable second
-- disjunct or a missing order must keep this branch open.
private def orderedActions (ordered flip : Bool) : Bool :=
  let a := fact "A" []
  let d := fact "D" []
  let g := GF.guarded .all [.time "x", .time "y"] [.action a "x", .action d "y"]
    (.disj [.ato (.teq "x" "y"), .ato (if flip then .less "x" "y" else .less "y" "x")])
  let Γ : System := {
    formulas := [g], less := if ordered then [("i","j")] else []
    nodes := [⟨"i", .proto "P", [], [a], []⟩, ⟨"j", .proto "P", [], [d], []⟩] }
  (closeOrderedActions dhT (benvOf dhT false false) Γ "i" "j").isSome

#guard orderedActions true false
#guard !orderedActions true true
#guard !orderedActions false false

-- A premise source supplies a Gen action through a relay. Both of its
-- cases must put Gen before the consumer, with the right argument.
private def earlierSource (ordered correct : Bool) : Except String Bool := do
  let key := ex (.pub "g") (ms "e")
  let need := fact "Key" [key]
  let gen := fun x => fact "Gen" [x]
  let g := GF.guarded .all [.time "j"] [.action (gen key) "j"]
    (.guarded .all [] [.less "j" "i"] gfalse)
  let Γ : System := { nodes := [⟨"i", .proto "Use", [need], [], []⟩], formulas := [g] }
  let supply (before : Bool) (t : TheoryTerm) : System :=
    { nodes := [⟨"o", .proto "Origin", [], [gen t], []⟩, ⟨"r", .proto "Relay", [], [], [need]⟩],
      less := if before then [("o", "r")] else [], iface := ⟨[key], ["h", "r"]⟩ }
  let other := supply ordered (if correct then key else .pub "other")
  let src : Source := ⟨.prem, fact "Key" [ms "x"], "h", [(supply true key, 0), (other, 0)]⟩
  let ctx : Ctx := { tab := [⟨7, 0, src, []⟩] }
  let (proof, _) ← closeEarlierSource dhT ctx Γ 7 (benvOf dhT false false) {}
  pure (proof matches some (.step (.base (.source _)) [_, _]))

#guard (earlierSource true true).toOption == some true
#guard (earlierSource false true).toOption == some false
#guard (earlierSource true false).toOption == some false

-- A source can bind a variable of either the goal or the case. Check both
-- nodes and the shared formula, including a name used at two sorts.
private def sourceBindings (goal supplied : TheoryTerm) : Bool := Id.run do
  let key := fun t => fact "Key" [t]
  let shared := GF.ato (.teq "i" "i")
  let Γ : System := { nodes := [⟨"i", .proto "Use", [key goal], [], []⟩], formulas := [shared] }
  let Δ : System := {
    nodes := [⟨"j", .proto "Give", [], [], [key supplied]⟩],
    formulas := [shared, .ato (.action (key supplied) "j")], iface := ⟨[supplied], ["i", "j"]⟩ }
  let some [(J, σ)] := applyCaseWith Prod.mk synUnifier Γ (.ofList Γ.varsM) (.ofList Γ.varsT)
    (key goal) "i" .prem 0 (Δ, 0) {} | return false
  let [consumer, producer] := J.nodes | return false
  let t := goal.substF σ.app
  return t == supplied.substF σ.app && consumer.premises == [key t] &&
    producer.conclusions == [key t] && J.formulas == [shared, .ato (.action (key t) "j")] &&
    J.edges == ([(("j", 0), ("i", 0))] : List (NodePos × NodePos))

#guard sourceBindings (.pub "a") (ms "x")
#guard sourceBindings (ms "x") (.pub "a")
#guard sourceBindings (fr "x") (ms "x")
#guard !sourceBindings (.pub "a") (.pub "b")

-- A source application may drop every unifier of its second case.
-- Replaying the indicated continuation must still close that case itself.
private def redundantSource (closed : Bool) (keep := 0) : Except String Bool := do
  let need := fact "Key" []
  let Γ : System := { nodes := [⟨"i", .proto "Use", [need], [], []⟩] }
  let supply (dead : Bool) : System :=
    { nodes := [⟨"o", .proto "Origin", [], [], [need]⟩], iface := ⟨[], ["h", "o"]⟩,
      formulas := if dead then [gfalse] else [] }
  let src : Source := ⟨.prem, need, "h", [(supply true, 0), (supply closed, 0)]⟩
  let app := Json.arr #[Json.mkObj [("ev", .str "rename"), ("map", .arr #[])]]
  let goal := Json.mkObj [("ev", .str "premise"), ("p", .arr #[exportVar "i" "node", .num 0])]
  let e := Json.mkObj [("ev", .str "source"), ("srcId", .num 7), ("caseId", .num 0),
    ("goal", goal), ("app", app), ("inst", .arr #[]), ("refinedIdx", .num 0)]
  let dropped := Json.mkObj [("why", .str "redundant"), ("srcId", .num 7), ("caseId", .num 1),
    ("compared", .str "refineEnd"), ("renaming", .arr #[]), ("keep", Lean.toJson keep), ("log", app)]
  let ctx : Ctx := {
    tab := [⟨7, 0, src, [{ system := supply true, cases := [0] }, { system := supply closed, cases := [1] }]⟩],
    nodePruned := some (if keep == 0 then [dropped] else [dropped.setObjVal! "keep" (.num 0), dropped])
    corr := { m := ({} : Std.HashMap String Img).insert "i:node" (.n "i") } }
  let last := Json.mkObj [("ev", .str "contradiction"), ("method", .str "from formulas")]
  let (tree, _) ← applySrc dhT ctx Γ 7 goal [([e, last], .pruned "eqStore")] (benvOf dhT false false) {}
  pure (tree matches .step (.base (.source _)) [_, _])

#guard (redundantSource true).toOption == some true
#guard (redundantSource false).toOption == none
#guard (redundantSource true 1).toOption == none

-- Separate premise sources may supply two actions required at one time.
-- Both uniqueness of the producer and linearity of its output matter.
private def jointSources (unique linear correct : Bool) (srcId : Option Nat := some 7) : Except String Bool := do
  let val := ms "z"
  let x := ex (.pub "a") (.pub "e")
  let y := ex (.pub "b") (.pub "e")
  let role := fact "Begin" []
  let once := GF.guarded .all [.time "u", .time "v"] [.action role "u", .action role "v"]
    (.ato (.teq "u" "v"))
  let g := GF.guarded .all [.time "j", .msg ⟨"z", .msg⟩]
    [.action (fact "First" [x]) "j", .action (fact "Last" [y]) "j",
     .eq x (ex (.pub "a") val), .eq y (ex (.pub (if correct then "b" else "a")) val)] gfalse
  let need := fun t => fact "Input" [t]
  let Γ : System := {
    nodes := [⟨"i", .proto "Use", [need x, need y], [], []⟩],
    formulas := if unique then [g, once] else [g] }
  let token := { fact "Token" [] with persistent := !linear }
  let supply (a b t : TheoryTerm) : System :=
    { nodes := [⟨"p", .proto "Start", [], [role], [token]⟩,
        ⟨"o", .proto "Origin", [token], [fact "First" [a], fact "Last" [b]], [need a, need b]⟩],
      edges := [(("p", 0), ("o", 0))], iface := ⟨[t], ["h", "o"]⟩ }
  let src : Source := ⟨.prem, need (ms "m"), "h",
    [(supply x (ex (.pub "b") (ms "v")) x, 0), (supply (ex (.pub "a") (ms "u")) y y, 1)]⟩
  let ctx : Ctx := { tab := [⟨7, 0, src, []⟩] }
  let (proof, _) ← closeJointSources dhT ctx Γ srcId (benvOf dhT false false) {}
  pure (proof matches some (.step (.base (.source _)) [.step (.base (.source _)) [_]]))

#guard (jointSources true true true).toOption == some true
#guard (jointSources false true true).toOption == some false
#guard (jointSources true false true).toOption == some false
#guard (jointSources true true false).toOption == some false
-- Before an explicit source split, the first matching premise selects a
-- source. An explicit but absent source must not trigger this fallback.
#guard (jointSources true true true none).toOption == some true
#guard (jointSources true false true none).toOption == some false
#guard (jointSources true true true (some 8)).toOption == some false

-- In a base case equality or strict growth is immediate. When both
-- premises come from recursive cases, use the induction hypothesis on
-- their predecessors. A different base or missing hypothesis keeps a case open.
private def predecessorProof (ih correct : Bool) : Except String Bool := do
  let T := { dhT with sig := Signature.multisets }
  let add := fun (x y : TheoryTerm) => (.app "union" [x, y] : TheoryTerm)
  let val := fun x => fact "Value" [x]
  let a := fun x => fact "Seen" [x]
  let x := ms "x"
  let y := ms "y"
  let grow := fun s t => GAtom.eq (add s (ms "z")) t
  let z := [QVar.msg ⟨"z", .msg⟩]
  let less := fun s t => GF.guarded .ex z [grow s t] (.conj [])
  let exclude := fun s t => GF.guarded .all z [grow s t] gfalse
  let g := GF.guarded .all [.msg ⟨"u", .msg⟩, .msg ⟨"v", .msg⟩, .time "p", .time "q"]
    [.action (a (ms "u")) "p", .action (a (ms "v")) "q"]
    (.disj [.ato (.teq "p" lastVar), .ato (.teq "q" lastVar), less (ms "u") (ms "v"),
      less (ms "v") (ms "u"), .ato (.eq (ms "u") (ms "v"))])
  let Γ : System := {
    nodes := [⟨"i", .proto "See", [val x], [a x], []⟩, ⟨"j", .proto "See", [val y], [a y], []⟩],
    formulas := [exclude x y, exclude y x, .guarded .all [] [.eq x y] gfalse] ++ (if ih then [g] else []),
    iface := ⟨[], [lastVar]⟩ }
  let supply (t : TheoryTerm) (actions : List (Tamarin.Semantics.Fact TheoryTerm)) : System :=
    { nodes := [⟨"o", .proto "Supply", [], actions, [val t]⟩], iface := ⟨[t], ["h", "o"]⟩ }
  let src : Source := ⟨.prem, val (ms "m"), "h",
    [(supply (.pub (if correct then "a" else "b")) [], 0),
     (supply (add (ms "w") (.pub "a")) [a (ms "w")], 0)]⟩
  let ctx : Ctx := { tab := [⟨7, 0, src, []⟩],
                     corr := { m := ({} : Std.HashMap String Img).insert lastKey (.n lastVar) } }
  let (proof, _) ← predecessorSources T ctx Γ (benvOf T false false) {}
  pure (proof matches some (.step (.base (.source _)) [_, _]))

#guard (predecessorProof true true).toOption == some true
#guard (predecessorProof false true).toOption == some false
#guard (predecessorProof true false).toOption == some false

-- Two consumers of one linear state. In the ordered case a second
-- occurrence of the same value contradicts the induction hypothesis.
-- A legitimate successor or an absent order must keep a case open.
private def orderedPremise (ordered equal : Bool) : Bool :=
  let add (x y : TheoryTerm) : TheoryTerm := .app "union" [x, y]
  let a : TheoryTerm := .pub "a"
  let val := fun k x => fact "State" [k, x]
  let act := fun k x => fact "Seen" [k, x]
  let seed : Rule := ⟨"Seed", [fact "Fr" [fr "n"]], [], [val (fr "n") a]⟩
  let tick : Rule := ⟨"Tick", [val (fr "n") (ms "x")], [act (fr "n") (ms "x")],
    [val (fr "n") (add (ms "x") a)]⟩
  let T := { dhT with sig := Signature.multisets, rules := [seed, tick] }
  let node (i : TimepointVar) (t : TheoryTerm) : Node :=
    ⟨i, .proto "Tick", [val (fr "s") t], [act (fr "s") t], [val (fr "s") (add t a)]⟩
  let g := GF.guarded .all [.msg ⟨"u", .msg⟩, .msg ⟨"v", .msg⟩, .time "p", .time "q"]
    [.action (act (fr "s") (ms "u")) "p", .action (act (fr "s") (ms "v")) "q"]
    (.disj [.ato (.teq "p" lastVar), .ato (.teq "q" lastVar), .ato (.less "q" "p"),
      .guarded .ex [.msg ⟨"z", .msg⟩] [.eq (add (ms "u") (ms "z")) (ms "v")] (.conj [])])
  let Γ : System := {
    nodes := [node "i" (ms "v0"), node "j" (if equal then ms "v0" else add (ms "v0") a)],
    formulas := [g], less := if ordered then [("i", "j")] else [], iface := ⟨[], [lastVar]⟩ }
  (closeOrderedPremise T (benvOf T false false) Γ).isSome

#guard orderedPremise true true
#guard !orderedPremise true false
#guard !orderedPremise false true

-- A missing inequality may be skipped only if the checker can
-- independently show it is true. The final contradiction is separate.
private def replayAbsent (rhs : String) (truth : Bool) : Except String Bool := do
  let c (n : String) := Json.mkObj [("c", .str n), ("t", .str "pub")]
  let eq := Json.mkObj [("eq", .arr #[c "a", c rhs])]
  let bot := Json.mkObj [("disj", .arr #[])]
  let g := Json.mkObj [("q", .str "all"), ("vars", .arr #[]), ("guards", .arr #[eq]), ("body", bot)]
  let e := Json.mkObj [("ev", .str "evalAtoms"), ("f", g),
    ("f2", if truth then Json.mkObj [("conj", .arr #[])] else bot)]
  let last := Json.mkObj [("ev", .str "contradiction"), ("method", .str "from formulas")]
  let (tree, _) ← replay dhT {} { formulas := [gfalse] } [([e, last], .pruned "eqStore")]
    (benvOf dhT false false) {}
  pure (tree matches .step (.base (.disj (.disj []))) [])

#guard (replayAbsent "b" true).toOption == some true
#guard (replayAbsent "a" true).toOption == none
#guard (replayAbsent "b" false).toOption == none

-- The stale result says i differs from itself. The checker needs a real
-- clash on i, even when the exporter says this branch is impossible.
private def replayNodeClash (other : String) (logged := true) : Except String Bool := do
  let i := Json.mkObj [("v", exportVar "i" "node")]
  let g := Json.mkObj [("ato", Json.mkObj [("eq", .arr #[i, i])])]
  let e := Json.mkObj [("ev", .str "evalAtoms"), ("f", g), ("f2", Json.mkObj [("disj", .arr #[])])]
  let Γ : System := {
    formulas := [.ato (.teq "i" "i")]
    nodes := [⟨"i", .proto "P", [], [], []⟩, ⟨"i", .proto other, [], [], []⟩] }
  let ctx : Ctx := { corr := { m := ({} : Std.HashMap String Img).insert "i:node" (.n "i") } }
  let (tree, _) ← replay dhT ctx Γ [(if logged then [e] else [], .pruned "eqStore")] (benvOf dhT false false) {}
  pure (tree matches .step (.base (.nodeUnify _)) [])

#guard (replayNodeClash "Q").toOption == some true
#guard (replayNodeClash "P").toOption == none

-- The store can also discard the merged node before another event.
#guard (replayNodeClash "Q" false).toOption == some true
#guard (replayNodeClash "P" false).toOption == none

-- After solving Fr(x), an equation logged with x refers to the fresh
-- name substituted by the checker. An unrelated y remains unconstrained.
private def replayFr (name : String) : Except String Bool := do
  let Γ : System := {
    nodes := [⟨"i", .proto "P", [fact "Fr" [ms "x"]], [], []⟩]
    formulas := [.ato (.eq (ms name) (.pub "k"))] }
  let m := (({} : Std.HashMap String Img).insert "i:node" (.n "i")).insert "x:msg" (.t (ms "x"))
  let ctx : Ctx := { corr := { m := m.insert "y:msg" (.t (ms "y")) } }
  let j := exportVar "j" "node"
  let solve := Json.mkObj [("ev", .str "exploitFr"), ("id", exportVar "i" "node"), ("j", j),
    ("prem", .num 0), ("new", .arr #[j, exportVar "n" "fresh"])]
  let v := Json.mkObj [("v", exportVar name "msg")]
  let k := Json.mkObj [("c", .str "k"), ("t", .str "pub")]
  let a := Json.mkObj [("eq", .arr #[v, k])]
  let eq := Json.mkObj [("ev", .str "fatom"), ("f", Json.mkObj [("ato", a)])]
  let (tree, _) ← replay dhT ctx Γ [([solve, eq], .pruned "eqStore")] (benvOf dhT false false) {}
  pure (tree matches .step (.base (.premise ..)) [.step (.base (.eq ..)) []])

#guard (replayFr "x").toOption == some true
#guard (replayFr "y").toOption == none

-- A goal may specialize a premise to Fr($party) before the solve event.
-- A message or fresh variable still admits a case and cannot close here.
private def replaySpecializedFr (sort : MSort) : Except String Bool := do
  let Γ : System := { nodes := [⟨"i", .proto "P", [fact "Fr" [.var ⟨"party", sort⟩]], [], []⟩] }
  let ctx : Ctx := { corr := { m := ({} : Std.HashMap String Img).insert "i:node" (.n "i") } }
  let j := exportVar "j" "node"
  let solve := Json.mkObj [("ev", .str "exploitFr"), ("id", exportVar "i" "node"), ("j", j),
    ("prem", .num 0), ("new", .arr #[j, exportVar "n" "fresh"])]
  let (tree, _) ← replay dhT ctx Γ [([solve], .pruned "eqStore")] (benvOf dhT false false) {}
  pure (tree matches .step (.base (.premise _ 0 [])) [])

#guard (replaySpecializedFr .pub).toOption == some true
#guard (replaySpecializedFr .msg).toOption == none
#guard (replaySpecializedFr .fresh).toOption == none

-- A dead equation problem reports a failure of its own arm. The checker
-- has applied that arm already. Only an actual redex can close these nodes.
private def deadArm (t : TheoryTerm) : Except String Bool := do
  let Γ : System := { nodes := [⟨"n", .proto "Start", [], [], [fact "Out" [t]]⟩] }
  let e := Lean.Json.mkObj [("ev", .str "eqs"), ("dead", .bool true),
    ("armDisj", .num 5), ("disj", .num 5)]
  let (tree, _) ← replay dhT {} Γ [([e], .pruned "eqStore")] (benvOf dhT false false) {}
  pure (tree matches .step (.base (.nonNormal ..)) [])

#guard (deadArm (ex power (fr "j"))).toOption == some true
#guard (deadArm power).toOption == none

-- A dead source application can empty a previously pending disjunction.
-- Its record alone cannot refute a live alternative of that disjunction.
private def deadPending (t : TheoryTerm) : Except String Bool := do
  let Γ : System := { disjs := [⟨3, [[(fr "n", t)]]⟩] }
  let ctx : Ctx := { disjs := [{ tid := 7, ref := .pending 3, alts := [[0]] }] }
  let e := Lean.Json.mkObj [("ev", .str "eqs"), ("dead", .bool true)]
  let x := Lean.Json.mkObj [("ev", .str "eqSimp"), ("rule", .str "apply"),
    ("id", .num 7), ("from", .arr #[])]
  let (tree, _) ← replay dhT ctx Γ [([e, x], .pruned "eqStore")] (benvOf dhT false false) {}
  pure (tree matches .step (.base (.disjSplit 3 _ _)) [])

#guard (deadPending (.pub "c")).toOption == some true
#guard (deadPending (fr "m")).toOption == none

-- Unifier images preserve typed variables, including punctuation in names.
#guard imageMatch [] [(ms "x:1", ms "y:2")] ==
  some [(⟨"x:1", .msg⟩, ⟨"y:2", .msg⟩)]
#guard (imageMatch [] [(ms "x", fr "x")]).isNone
#guard (imageMatch [] [(ms "x", ms "a"), (ms "y", ms "a")]).isNone
#guard (imageMatch [] [(ms "x", ms "x")] [⟨"x", .msg⟩]) == some []
#guard (imageMatch [] [(ms "x", ms "y")] [⟨"x", .msg⟩]).isNone
#guard (imageMatch [] [(ms "x", ms "y")] [⟨"y", .msg⟩]).isNone

-- A later constraint forces backtracking across a regrouped product.
#guard (imageMatch ["mult"]
  [(mul (ms "x") (mul (ms "y") (ms "z")), mul (mul (ms "a") (ms "b")) (ms "c")),
   (ms "x", ms "c"), (ms "z", ms "a")]).isSome

-- The product occurs before the fact that determines which factor is x.
private def keyFacts (x y z : TheoryTerm) :=
  [fact "In" [ex (.pub "g") (mul x y)], fact "Key" [z]]

#guard (arrangeFacts ["mult"] (keyFacts (fr "x") (fr "y") (fr "x"))
  (keyFacts (fr "b") (fr "a") (fr "a"))).map Prod.snd ==
    some (keyFacts (fr "y") (fr "x") (fr "x"))
#guard (arrangeFacts ["mult"] (keyFacts (fr "x") (fr "y") (fr "x"))
  (keyFacts (fr "b") (fr "a") (fr "c"))).isNone

-- The exporter gives the same origin for both positions. The other positions move by
-- the change in group size, including when the checker finds no unifier.
#guard expandIndices 1 2 [[1], [2], [1], [0]] == [[1, 2], [3], [1, 2], [0]]
#guard expandIndices 1 0 [[1, 2], [3], [1, 2], [0]] == [[1], [2], [1], [0]]

-- After identifying two left sides, the repeated x forces the local k to be
-- "a". The checker's next factoring can now see the same value for y.
private def repeatedLeft : Except String Bool := do
  let A : Alt := [(ms "x", ms "k"), (ms "x", .pub "a"), (ms "y", ms "k")]
  let Γ : System := { disjs := [⟨5, [A]⟩] }
  let test : BM Bool := do
    let ([.disjExpand 5 0 _], Γ', [[0]]) ← expandAlts dhT Γ 5 [0] [[0]]
      | bfail "expected one expansion"
    let _ ← factorStep dhT Γ' 5 [(⟨"y", .msg⟩, .pub "a")]
    pure true
  let (ok, _) ← test (benvOf dhT false false) {}
  pure ok

#guard repeatedLeft.toOption == some true

-- Simulate a two-answer expansion, then split the resulting alternatives with
-- ordinary syntactic unification. Record the selected positions in checker order.
private def selectGroup (bindings : List Subst) : Except String (List Nat) := do
  let x : Var := ⟨"x", .msg⟩
  let Γ : System := { disjs := [⟨5, [[(.var x, .pub "group")]]⟩] }
  let U : Unifier := ⟨fun keep eqs =>
    if eqs == [(.var x, .pub "group")] then some [[(x, .pub "a")], [(x, .pub "b")]]
    else synUnifier.run keep eqs⟩
  let test : BM BTree := do
    let ([.disjExpand 5 0 _], Γ', alts) ← expandAlts dhT Γ 5 [0, 0] [[0], [0]]
      | bfail "expected an expansion"
    selectAlts dhT Γ' 5 "test" (alts.zip bindings) fun k _ _ _ Δ =>
      pure (.leaf { system := Δ, cases := [k] })
  let (tree, _) ← test { benvOf dhT false false with U } {}
  pure (tree.leaves.flatMap fun l => l.cases)

private def choose (s : String) : Subst := [(⟨"x", .msg⟩, .pub s)]
#guard (selectGroup [choose "b", choose "a"]).toOption == some [1, 0]
-- Reassign the unconstrained selection to leave the only match for "a" available.
#guard (selectGroup [[], choose "a"]).toOption == some [1, 0]
#guard (selectGroup [choose "a", choose "a"]).toOption == none
-- The missing case has no closing proof.
#guard (selectGroup [choose "a"]).toOption == none

-- Specialization can refute a singleton before its exported continuation.
-- Selecting a live alternative still has to replay that continuation.
private def specializedSelection (t : TheoryTerm) : Except String Bool := do
  let Γ : System := { disjs := [⟨5, [[(fr "n", t)]]⟩] }
  let test := selectAlts dhT Γ 5 "test" [([0], [])] fun _ _ _ _ _ =>
    bfail "the continuation has no proof"
  let (tree, _) ← test (benvOf dhT false false) {}
  pure (tree matches .step (.base (.disjSplit 5 _ _)) [])

#guard (specializedSelection (.pub "a")).toOption == some true
#guard (specializedSelection (fr "m")).toOption == none

-- Even when a redex could close the only system, a matching selection
-- must resume with the name supply immediately after the split's locals.
private def singletonResume (index : Nat) : Except String Bool := do
  let Γ : System := { nodes := [⟨"n", .proto "P", [], [], [fact "Out" [ex power (fr "j")]]⟩],
                      disjs := [⟨5, [[(ms "x", ms "u")]]⟩] }
  let test := selectAlts dhT Γ 5 "test" [([index], [])] fun _ _ _ _ Δ => do
    pure (.leaf { system := Δ, cases := [← nextNum] })
  let (.step (.base (.disjSplit 5 [p] [])) [.leaf l], s) ← test (benvOf dhT false false) { next := 4 }
    | throw "missing continuation"
  pure (p.ren == [(⟨"u", .msg⟩, ⟨"u'4", .msg⟩)] && l.cases == [5] && s.next == 6)

#guard (singletonResume 0).toOption == some true
#guard (singletonResume 1).toOption == none

-- A factor can itself be impossible. The closing step needs no further
-- substitution when it produces zero systems.
private def closedFactor : Except String Bool := do
  let Γ : System := { disjs := [⟨5, [[(fr "n", .pub "a")]]⟩] }
  let env := benvOf dhT false false
  let (f, _) ← factorStep dhT Γ 5 [(⟨"n", .fresh⟩, .pub "a")] env {}
  pure (f.next.isNone && f.bindings.isEmpty && (f.step.applyU env.U dhT env.tabs [] Γ).map List.length == some 0)

#guard closedFactor.toOption == some true

-- Identification compares the two images within each alternative, including
-- different orderings and associations of a product below another function.
private def identifyImages (sig : Signature) (last : String) : Bool :=
  let x : Var := ⟨"x", .msg⟩
  let y : Var := ⟨"y", .msg⟩
  let lhs := ex (.pub "g") (mul (ms "a") (mul (ms "b") (ms "c")))
  let rhs := ex (.pub "g") (mul (mul (ms "c") (ms last)) (ms "b"))
  let Γ : System := { disjs := [⟨5, [[(.var x, lhs), (.var y, rhs)],
    [(.var x, .pub "d"), (.var y, .pub "d")]]⟩] }
  (disjFactorStep synUnifier { dhT with sig } 5 [] [(x,y)] [] [[],[]] Γ).isSome

#guard identifyImages dhT.sig "a"
#guard !identifyImages dhT.sig "other"
#guard !identifyImages {} "a"

-- The arranged pattern has to fit all alternatives in one order.
private def factorOrder (last : TheoryTerm) : Except String Bool := do
  let fst := mul (.pub "b") (mul (.pub "a") (.pub "c"))
  let Γ : System := { disjs := [⟨5, [[(ms "x", fst)], [(ms "x", last)]]⟩] }
  let env := benvOf dhT false false
  let p := mul (mul (.pub "c") (.pub "a")) (ms "y")
  let (f, _) ← factorStep dhT Γ 5 [(⟨"x", .msg⟩, p)] env {}
  let some next := f.next | return false
  let some [expected] := f.step.applyU env.U dhT env.tabs [] Γ | return false
  pure (System.eqv (sigSyms dhT.sig) next expected)

#guard (factorOrder (mul (.pub "d") (mul (.pub "a") (.pub "c")))).toOption == some true
#guard (factorOrder (mul (.pub "d") (mul (.pub "c") (.pub "a")))).toOption == none
#guard (factorOrder (mul (.pub "d") (mul (.pub "a") (.pub "e")))).toOption == none

private def unsupplied (t : TheoryTerm) (filled := false) :=
  let Γ : System := {
    nodes := [⟨"i", .proto "P", [frFact t], [], []⟩]
    edges := if filled then [(("j", 0), ("i", 0))] else [] }
  (impossibleFreshPremise dhT (benvOf dhT false false) Γ).isSome

#guard unsupplied (.pub "constant")
#guard !unsupplied (fr "n")
#guard !unsupplied (.pub "constant") true

-- The first disjunction stays live. The second closes only if *all*
-- of its alternatives contradict the fresh sort.
private def otherPending (last : TheoryTerm) : Except String Bool := do
  let Γ : System := { disjs := [⟨4, [[(ms "x", .pub "a")]]⟩,
                                 ⟨5, [[(fr "n", .pub "a")], [(fr "n", last)]]⟩] }
  let (tree, _) ← closePending dhT Γ (benvOf dhT false false) {}
  pure (tree matches some (.step (.base (.disjSplit 5 _ _)) []))

#guard (otherPending (.pub "b")).toOption == some true
#guard (otherPending (fr "m")).toOption == some false

-- The checker groups the product as (a*b)*c, the log as a*(b*c).
-- The log's bindings are usable only where the system observes their product.
private def regroupProduct (ts : List TheoryTerm) : Bool :=
  let Γ : System := { iface := { tms := ts } }
  let own : Subst := [(⟨"x", .msg⟩, mul (.pub "a") (.pub "b")), (⟨"y", .msg⟩, .pub "c")]
  let log : Subst := [(⟨"x", .msg⟩, .pub "a"), (⟨"y", .msg⟩, mul (.pub "b") (.pub "c"))]
  let pairs := log.map fun (x, t) => (own.app x, t)
  (regroupSelection dhT Γ (Γ.substF own.app) own log pairs).map Prod.fst == some log

#guard regroupProduct [mul (ms "x") (ms "y")]
#guard !regroupProduct [mul (ms "x") (ms "y"), ms "x"]
#guard !regroupProduct []

-- A regrouping of two KU actions must preserve other uses of the factors,
-- including a compound KU action at an unrelated timepoint.
private def regroupUnion (observe : Bool) (last : String) : Bool :=
  let T := { dhT with sig := dhT.sig.merge Signature.multisets }
  let union := fun (a b : TheoryTerm) => (.app "union" [a, b] : TheoryTerm)
  let ku := fun i t => GF.ato (.action (kuAct t) i)
  let other := ku "u" (ex (ms "x") (fr "k"))
  let Γ : System := { formulas := [ku "i" (ms "x"), ku "j" (ms "y")] ++
      (if observe then [other] else []) }
  let own : Subst := [(⟨"x", .msg⟩, union (.pub "a") (.pub "b")), (⟨"y", .msg⟩, .pub "c")]
  let log : Subst := [(⟨"x", .msg⟩, .pub "a"), (⟨"y", .msg⟩, union (.pub "b") (.pub last))]
  (regroupKU T Γ (Γ.substF own.app) own log).isSome

#guard regroupUnion false "c"
#guard !regroupUnion false "d"
#guard !regroupUnion true "c"

private def hintVar : Var := ⟨"hint", .msg⟩
#guard singletonHints dhT [hintVar] [(ms "x", .var hintVar), (.pub "a", .var hintVar)] ==
  some [(hintVar, ms "x")]
#guard (singletonHints dhT [] [(ms "x", .var hintVar)]).isNone
#guard (singletonHints dhT [hintVar] [(.pub "a", .var hintVar), (.pub "b", .var hintVar)]).isNone
#guard (singletonHints dhT [hintVar] [(ms "x", .var hintVar), (.pub "a", .pub "b")]).isNone

-- Only the second variant is listed. It becomes position zero after a split.
-- The missing variant must close, even when the listed one factors perfectly.
private def factorSecond (extra : Alt) : Except String (List (List Nat)) := do
  let D : Disj := ⟨5, [extra, [(ms "x", .pub "a")]]⟩
  let Γ : System := { disjs := [D] }
  let ent : DEntry := ⟨1, .pending 5, [[1]]⟩
  let test : BM (List (List Nat)) := do
    let (f, ent', wrap) ← factorListed dhT Γ D ent (choose "a")
    let .step (.base (.disjSplit 5 [pick] [])) [.leaf _] := wrap (.leaf { system := Γ, cases := [] })
      | bfail "expected the split with no unifier and a continuation"
    if pick.k != 0 then bfail "wrong index"
    let _ ← f.openCase
    pure ent'.alts
  let (alts, _) ← test (benvOf dhT false false) {}
  pure alts

#guard (factorSecond [(ms "x", .pub "b"), (ms "x", .pub "c")]).toOption == some [[0]]
#guard (factorSecond [(ms "x", .pub "b")]).toOption == none

-- The first factoring binds a pair of placeholders for the two terms
-- of a union. The second factoring has to identify both placeholders
-- with the system variables in the order the checker actually used.
private def orderedShared (swap : Bool) : Except String Bool := do
  let T := { dhT with sig := dhT.sig.merge Signature.multisets }
  let union := fun (a b : TheoryTerm) => (.app "union" [a, b] : TheoryTerm)
  let t := fun a b => Term.app "exp" [union a b, ms "c"]
  let alt := fun a b => ([(ms "x", t a b), (ms "v", ms "u"), (ms "w", ms "r"),
                           (ms "c", ms "c")] : Alt)
  let D : Disj := ⟨7, [alt (ms "r") (ms "u"),
                       if swap then alt (ms "u") (ms "r") else alt (ms "r") (ms "u")]⟩
  let Γ : System := { disjs := [D] }
  let shared : Subst := [(⟨"x", .msg⟩, t (ms "v") (ms "w"))]
  let test : BM Bool := do
    let mut sys := Γ
    for fe in ← sharedFactors Γ (orientShared T D shared) do
      sys ← (← factorStep T sys D.id fe).openCase
    pure true
  let (ok, _) ← test (benvOf T false false) {}
  pure ok

#guard (orderedShared false).toOption == some true
#guard (orderedShared true).toOption == none

-- The first argument of a product is fresh in both orientations. The next
-- identification tells us which one the log means. An apply has a null factor.
private def productOrder (symbol : String) : Except String TheoryTerm := do
  let log ← Lean.Json.parse r#"[
    {"ev":"eqSimp","id":3,"rule":"apply","factor":null},
    {"ev":"eqSimp","id":3,"rule":"abstractSortedVar","new":[{"n":"t","i":0,"s":"fresh"}],
      "factor":[{"v":{"n":"a","i":0,"s":"msg"},"t":{"v":{"n":"t","i":0,"s":"fresh"}}}]},
    {"ev":"eqSimp","id":3,"rule":"identify",
      "factor":[{"v":{"n":"t","i":0,"s":"fresh"},"t":{"v":{"n":"y","i":0,"s":"fresh"}}}]}
  ]"#
  let A : Alt := [(ms "a", fr "u"), (ms "b", fr "v"), (fr "y", fr "v")]
  let Γ : System := { disjs := [⟨5, [A]⟩] }
  let m := ({} : Std.HashMap String Img).insert "a:msg" (.t (ms "a"))
  let c : Corr := { m := (m.insert "b:msg" (.t (ms "b"))).insert "y:fresh" (.t (fr "y")) }
  let bs : Subst := [(⟨"x", .msg⟩, .app symbol [ms "a", ms "b"])]
  let events := (← log.getArr?).toList
  let test : BM TheoryTerm := do
    let ctx ← orientFactor dhT Γ { corr := c } 5 3 bs events
    ctx.corr.imgV "test" ⟨"a", .msg⟩
  let (t, _) ← test (benvOf dhT false false) {}
  pure t

#guard (productOrder "mult").toOption == some (ms "b")
#guard (productOrder "exp").toOption == some (ms "a")

-- The matcher already equates u and v. At the arm singleton x and y
-- are still distinct. The following events will use t and w for them.
private def beforeIdentification (loose : Bool) : Except String Bool := do
  let e ← Lean.Json.parse r#"{"ev":"eqs","k":0,"armDisj":2,"unifiers":[[
    {"v":{"n":"x","i":0,"s":"msg"},"t":{"v":{"n":"u","i":0,"s":"msg"}}},
    {"v":{"n":"y","i":0,"s":"msg"},"t":{"v":{"n":"v","i":0,"s":"msg"}}}]],
    "matcher":[
    {"v":{"n":"u","i":0,"s":"msg"},"t":{"v":{"n":"t","i":0,"s":"msg"}}},
    {"v":{"n":"v","i":0,"s":"msg"},"t":{"v":{"n":"t","i":0,"s":"msg"}}}]}"#
  let arm ← Lean.Json.parse r#"{"ev":"eqSimp","rule":"singleton","id":2,
    "new":[{"n":"t","i":0,"s":"msg"},{"n":"w","i":0,"s":"msg"}],"factor":[
    {"v":{"n":"x","i":0,"s":"msg"},"t":{"v":{"n":"t","i":0,"s":"msg"}}},
    {"v":{"n":"y","i":0,"s":"msg"},"t":{"v":{"n":"w","i":0,"s":"msg"}}}]}"#
  let Γ : System := {
    disjs := if loose then [⟨looseDisjBase, elemAltsT (ms "c") (ms "e")⟩] else []
    iface := { tms := [ms "x", ms "y"] } }
  let m := ({} : Std.HashMap String Img).insert "x:msg" (.t (ms "x"))
  let ctx : Ctx := { corr := { m := m.insert "y:msg" (.t (ms "y")) } }
  let b : UBr := { pre := [], ev := some e, post := [arm], cont := .caseEnd 0 }
  let test := fork dhT ctx Γ [(Γ, [])] [b] none
  let ([.cert (.leaf leaf) _], _) ← test (benvOf dhT false false) {} | throw "expected a leaf"
  unless leaf.cases.contains 0 do throw "missing case"
  let names := leaf.names
  pure (names["t:msg"]? == some (.t (ms "x")) && names["w:msg"]? == some (.t (ms "y")) &&
    (names["u:msg"]?).isSome && (names["v:msg"]?).isSome)

#guard (beforeIdentification false).toOption == some true
-- A pending membership must not preempt the retry with the original arm.
#guard (beforeIdentification true).toOption == some true

-- The source has declared its new name as y. Splitting the singleton
-- identifies x with y before the continuation sees this name.
private def declaredSingleton : Except String Bool := do
  let Γ : System := {
    iface := ⟨[fr "x", fr "y"], []⟩,
    disjs := [⟨5, [[(fr "x", fr "u"), (fr "y", fr "u")]]⟩] }
  let m := ({} : Std.HashMap String Img).insert "x:fresh" (.t (fr "x"))
  let c := Corr.declare { m := m.insert "y:fresh" (.t (fr "y")) } [("z:fresh", .t (fr "y"))]
  let ctx : Ctx := { corr := c, disjs := [{ tid := 5, ref := .pending 5, alts := [[0]] }] }
  let e ← Lean.Json.parse r#"{"ev":"eqSimp","rule":"singleton","id":5,
    "new":[{"n":"z","i":0,"s":"fresh"}],"factor":[
    {"v":{"n":"x","i":0,"s":"fresh"},"t":{"v":{"n":"z","i":0,"s":"fresh"}}},
    {"v":{"n":"y","i":0,"s":"fresh"},"t":{"v":{"n":"z","i":0,"s":"fresh"}}}]}"#
  let (tree, _) ← replay dhT ctx Γ [([e], .caseEnd 0)] (benvOf dhT false false) {}
  let .step _ [.leaf leaf] := tree | return false
  unless leaf.cases.contains 0 do return false
  let names := leaf.names
  pure (names["z:fresh"]? == names["x:fresh"]? && (names["z:fresh"]?).isSome)

#guard declaredSingleton.toOption == some true

-- The second premise mentions the freshly consumed value. Freshness
-- rules out both systems. Only the first also lacks a supplier for Key.
private def deadFreshPremise (supply : Bool) : Except String Bool := do
  let ps := [fact "Fr" [fr "x"], fact "Key" [fr "x"]]
  let consumer : Rule := ⟨"Consumer", ps, [], []⟩
  let supplier : Rule := ⟨"Supplier", [fact "In" [ms "k"]], [], [fact "Key" [ms "k"]]⟩
  let T := { dhT with rules := consumer :: (if supply then [supplier] else []) }
  let n : Node := ⟨"n", .proto "Consumer", ps, [], []⟩
  let Γ : System := { nodes := [n] }
  let b := benvOf T false false
  let (some (.step (.base (.freshOrder _ _ _ _)) []), _) ← closeFreshAlt T Γ b {} | return false
  let missing := (Step.premise n.id 1 []).applyU b.U T b.tabs [] Γ
  pure ((missing matches some []) == !supply)

#guard (deadFreshPremise false).toOption == some true
#guard (deadFreshPremise true).toOption == some true

-- A split binds x, then another disjunction binds y. The total change to the
-- store includes both, but the first singleton only has to account for x.
private def armBindings (id : Nat) : Except String Subst := do
  let e ← Lean.Json.parse r#"{"ev":"split","armDisj":2,"subst":[
    {"v":{"n":"x","i":0,"s":"msg"},"t":{"c":"a","t":"pub"}},
    {"v":{"n":"y","i":0,"s":"msg"},"t":{"c":"b","t":"pub"}}]}"#
  let x ← Lean.Json.parse r#"{"ev":"eqSimp","rule":"singleton","factor":[
    {"v":{"n":"x","i":0,"s":"msg"},"t":{"c":"a","t":"pub"}}]}"#
  let m := ({} : Std.HashMap String Img).insert "x:msg" (.t (ms "x"))
  let c : Corr := { m := m.insert "y:msg" (.t (ms "y")) }
  let test := splitBindings c {} e (some (x.setObjVal! "id" (Lean.toJson id)))
  let (bs, _) ← test (benvOf dhT false false) {}
  pure bs

#guard (armBindings 2).toOption == some (choose "a")
-- A singleton of a different disjunction cannot supply the selected arm's bindings.
#guard (armBindings 3).toOption == some (choose "a" ++ [(⟨"y", .msg⟩, .pub "b")])

-- The log constrains neither of the two checker systems further. Each needs
-- its own continuation. Two compatible logs for a third system are ambiguous.
private def extraCases (arms systems : Nat) : Except String Nat := do
  let e ← Lean.Json.parse r#"{"ev":"eqs","free":[],"unifiers":[[],[]]}"#
  let brs : List UBr := (List.range arms).map fun k =>
    { pre := [], ev := some (e.setObjVal! "k" (Lean.toJson k)), post := [], cont := .caseEnd k }
  let test := fork dhT {} {} (List.replicate systems ({}, [])) brs none
  let (subs, _) ← test (benvOf dhT false false) {}
  pure (subs.filter (· matches .cert (.leaf _) _)).length

#guard (extraCases 1 2).toOption == some 2
#guard (extraCases 2 3).toOption == none

-- A redundant branch names a contradiction from a different source case.
-- A second fork in its own log must consume that closing hint exactly once.
private def nestedReplay (closed : Bool) : Except String Bool := do
  let atom ← Lean.Json.parse r#"{"ev":"fatom","f":{"ato":{"eq":[{"c":"a","t":"pub"},{"c":"a","t":"pub"}]}}}"#
  let eq ← Lean.Json.parse r#"{"ev":"eqs","k":0,"free":[],"unifiers":[[]]}"#
  let entry ← Lean.Json.parse r#"{"compared":"stepEnd","keep":"other","renaming":[]}"#
  let last ← Lean.Json.parse r#"{"ev":"contradiction","method":"from formulas"}"#
  let ctx : Ctx := { siblings := [{ name := "other", method := "contradiction", log := [.null, last], cases := [] }] }
  let Γ : System := { formulas := .ato (.eq (.pub "a") (.pub "a")) :: (if closed then [gfalse] else []) }
  let br := UBr.at [eq, atom, eq] (.pruned "redundant" entry)
  let (subs, _) ← fork dhT ctx Γ [(Γ, [])] [br] none (benvOf dhT false false) {}
  pure (subs matches [.cert (.step (.base (.eq _ _)) [.step (.base (.disj (.disj []))) []]) _])

#guard (nestedReplay true).toOption == some true
#guard (nestedReplay false).toOption == none

-- Four identical actions. A sibling reference can point forward or back.
-- Only cases with their own continuation allocate a name for their context.
private def goalBranches (same : List (Nat × Nat × List (Var × Var))) :
    Except String (List Nat × List (Nat × Nat × List (Var × Var)) × Nat) := do
  let a := fact "A" []
  let n : Node := ⟨"i", .proto "P", [], [a, a, a, a], []⟩
  let Γ : System := { nodes := [n], formulas := [.ato (.action a "i")] }
  let env := benvOf dhT false false
  let g : GoalStep := {
    step := fun cs => .actionAt a "i" (cs.filterMap fun | .act ai => some ai | _ => none)
    run := fun
      | .act i => actAtCaseWith (fun Δ σ => (Δ.applySubst σ, σ)) env.U Γ n a i
      | _ => none
    goal := fun _ => some a }
  let mk : BM Ctx := do
    let _ ← nextNum
    pure {}
  let cases := (List.range 4).map fun i => (GCase.act i, "action", mk, [UBr.at [] (.caseEnd i)])
  let (tree, state) ← goalCases dhT Γ g cases same env {}
  let refs := match tree with
    | .step (.base (.sameAs _ rs)) _ => rs
    | _ => []
  pure (tree.leaves.flatMap fun l => l.cases, refs, state.next)

#guard (goalBranches []).toOption == some ([0, 1, 2, 3], [], 4)
#guard (goalBranches [(3, 0, []), (1, 2, [])]).toOption == some ([0, 2], [(1, 2, []), (3, 0, [])], 2)
#guard (goalBranches [(1, 4, [])]).toOption == none
end

private def g : TheoryTerm := .pub "g"
/-- A `d_exp` node `i` with conclusion `KD(tc)`, and one with premise `KD(tp)`. -/
private def dexpC (i : String) (tc : TheoryTerm) : Node :=
  ⟨i, .destr "_exp", [kdFact (ex tc (ms "u")), kuFact (ms "w")], [], [kdFact tc]⟩
private def dexpP (i : String) (tp : TheoryTerm) : Node :=
  ⟨i, .destr "_exp", [kdFact tp, kuFact (ms "w")], [], [kdFact (ms "o")]⟩
private def dhChain (ts te : TheoryTerm) : System :=
  { nodes := [dexpC "a" ts, dexpP "b" te], chains := [(("a", 0), ("b", 0))] }

-- the destruction rules of DH conclude no new accessible root symbol once the exponent is
-- hidden, but not with every position visible, nor as subterms of their premises
#guard destrSub NDSpec.dh dhT
#guard !destrSub { NDSpec.dh with hidden := [] } dhT
#guard !destrSubTerm NDSpec.dh dhT
#guard destrSub .std dhT && destrSubTerm .std dhT
-- a rule like Tamarin's `d_xor` (`KD(x ⊕ y), KU(y ⊕ z) → KD(x ⊕ z)`) concludes a variable that
-- its `KD` premise lacks: the check rejects it, so no chain of it is declared impossible
private def xo (a b : TheoryTerm) : TheoryTerm := .app "xor" [a, b]
private def withDXor : NDSpec :=
  { NDSpec.std with
    rules := fun sig => NDSpec.std.rules sig ++
      [row (.destr "_xor") "d_xor" [kd (xo (v 1) (v 2)), ku (xo (v 2) (v 3))] [] [kd (xo (v 1) (v 3))]]
    special := fun sig r h => List.mem_append_left _ (NDSpec.std.special sig r h) }
private def xorT : Theory := { sig := Signature.exclusiveOr, rules := [], restrictions := [], lemmas := [] }
#guard destrSub .std xorT && !destrSub withDXor xorT
-- hidden positions may not be arguments of AC or commutative symbols
#guard !destrSub { NDSpec.dh with hidden := [("mult", 0)] } dhT

-- from `KD('g'^x)` no chain ends in a pair (the exponent `x` is hidden); it may end in an
-- exponentiation, and with no hidden position or from `KD(z^x)` nothing is known
#guard (impossibleChainStep NDSpec.dh.hidden (destrSub NDSpec.dh dhT) ("a", 0) ("b", 0)
  (dhChain (ex g (ms "x")) (.app "pair" [ms "p", ms "q"]))).map (·.length) == some 0
#guard (impossibleChainStep NDSpec.dh.hidden (destrSub NDSpec.dh dhT) ("a", 0) ("b", 0)
  (dhChain (ex g (ms "x")) (ex g (ms "y")))).isNone
#guard (impossibleChainStep [] (destrSub { NDSpec.dh with hidden := [] } dhT) ("a", 0) ("b", 0)
  (dhChain (ex g (ms "x")) (.app "pair" [ms "p", ms "q"]))).isNone
#guard (impossibleChainStep NDSpec.dh.hidden (destrSub NDSpec.dh dhT) ("a", 0) ("b", 0)
  (dhChain (ex (ms "z") (ms "x")) (.app "pair" [ms "p", ms "q"]))).isNone
-- a hidden list that the rules do not pass is refused
#guard (impossibleChainStep NDSpec.dh.hidden (destrSub .std dhT && false) ("a", 0) ("b", 0)
  (dhChain (ex g (ms "x")) (.app "pair" [ms "p", ms "q"]))).isNone

-- a chain from a `d_exp` node into a `d_exp` node: the direct edge and every extension by a
-- `d_exp` rule are forbidden, the others have no unifier, so no case remains; without the
-- deduction's forbidden edges the certificate would have to give the cases
#guard (chainStep synUnifier dhT (dgRules NDSpec.dh dhT) (NDSpec.dh.noEdge dhT.sig) ("a", 0) ("b", 0) false []
  (dhChain (ex g (ms "x")) (ms "z"))).map (·.length) == some 0
#guard (chainStep synUnifier dhT (dgRules NDSpec.dh dhT) (NDSpec.std.noEdge dhT.sig) ("a", 0) ("b", 0) false []
  (dhChain (ex g (ms "x")) (ms "z"))).isNone
-- the drop needs the start node's rule: from a protocol node it does not apply
#guard (chainStep synUnifier dhT (dgRules NDSpec.dh dhT) (NDSpec.dh.noEdge dhT.sig) ("a", 0) ("b", 0) false []
  { nodes := [⟨"a", .proto "P", [], [], [kdFact (ex g (ms "x"))]⟩, dexpP "b" (ms "z")],
    chains := [(("a", 0), ("b", 0))] }).isNone

/-! ## Non-normal terms modulo AC: the builder's matching, the checker's test -/

/-- The first rewriting rule of `sig` whose left side matches `t` (the builder's `bMatch`). -/
def redexOf (sig : Signature) (t : TheoryTerm) : Option (Nat × Subst) :=
  sig.rewriteRules.zipIdx.findSome? fun (r, k) => (Builder.bMatch sig r.lhs.toTerm t).map (k, ·)
private def iv1 (a : TheoryTerm) : TheoryTerm := .app "inv" [a]
/-- `inv(~k) * ~k`: a redex only modulo commutativity (the rule's side is `x * inv(x)`). -/
private def tInv : TheoryTerm := mul (iv1 (fr "k")) (fr "k")
private def nodeWith (t : TheoryTerm) : System := { nodes := [⟨"n", .proto "P", [], [], [fact "Out" [t]]⟩] }
-- The cancellation is split across the two children of a product.
private def closesProduct (t : TheoryTerm) : Bool := Id.run do
  let Γ := nodeWith t
  let some (.nonNormal i u k σ) := Builder.findRedex dhT Γ | return false
  return (nonNormalStep dhT i u k σ Γ).map (·.length) == some 0

#guard closesProduct (mul (mul (ms "x") (fr "k")) (iv1 (fr "k")))
#guard closesProduct (mul (fr "k") (iv1 (mul (ms "x") (fr "k"))))
#guard !closesProduct (mul (fr "k") (iv1 (mul (ms "x") (fr "m"))))

-- An explicit contradiction must find the same redex at its recorded position.
private def recordedProduct (nested : Bool) (name : String) : Except String Bool := do
  let varJ := fun n s => Lean.Json.mkObj [("v", exportVar n s)]
  let prod := fun a b => Lean.Json.mkObj [("k", .str "ac-builtin"), ("f", .str "Mult"), ("a", .arr #[a, b])]
  let inv := fun a => Lean.Json.mkObj [("k", .str "free"), ("f", .str "inv"), ("a", .arr #[a])]
  let x := varJ "x" "msg"
  let k := varJ "k" "fresh"
  let u := varJ name "fresh"
  let sub := if nested then prod k (inv (prod x u)) else prod (prod x k) (inv u)
  let term := if nested then mul (fr "k") (iv1 (mul (ms "x") (fr name)))
              else mul (mul (ms "x") (fr "k")) (iv1 (fr name))
  let place := Lean.Json.mkObj [("conc", .num 0), ("arg", .num 0)]
  let w := Lean.Json.mkObj [("node", exportVar "n" "node"), ("place", place), ("subterm", sub)]
  let ev := Lean.Json.mkObj [("method", .str "non-normal terms"), ("witness", w)]
  let m := (({} : Std.HashMap String Builder.Img).insert "n:node" (.n "n")).insert "x:msg" (.t (ms "x"))
  let m := (m.insert "k:fresh" (.t (fr "k"))).insert "m:fresh" (.t (fr "m"))
  let (tree, _) ← Builder.contradiction dhT { corr := { m } } (nodeWith term) ev (Builder.benvOf dhT false false) {}
  pure (tree matches .step (.base (.nonNormal ..)) [])

#guard (recordedProduct false "k").toOption == some true
#guard (recordedProduct true "k").toOption == some true
#guard (recordedProduct true "m").toOption == none
#guard (Builder.matchTermS [] (mul (ms "x") (iv1 (ms "x"))) tInv).isNone
#guard (redexOf Signature.diffieHellman tInv).isSome
#guard match redexOf Signature.diffieHellman tInv with
  | some (k, σ) => (nonNormalStep dhT "n" tInv k σ (nodeWith tInv)).map (·.length) == some 0
  | none => false
-- `~k * ~m` and `inv(~k)` are normal: no redex, and the checker refuses a claimed one
#guard (redexOf Signature.diffieHellman (mul (fr "k") (fr "m"))).isNone
#guard (redexOf Signature.diffieHellman (iv1 (fr "k"))).isNone
#guard match redexOf Signature.diffieHellman tInv with
  | some (k, σ) => (nonNormalStep dhT "n" (mul (fr "k") (fr "m")) k σ (nodeWith (mul (fr "k") (fr "m")))).isNone
  | none => false

/-! ## Forbidden exponentiation (`forbiddenExpStep`) -/

/-- A `d_exp` node `KD(a), KU(b) → KD('g' ^ d)`. -/
private def dexpF (b d : TheoryTerm) : System :=
  { nodes := [⟨"n", .destr "_exp", [kdFact (ms "a"), kuFact b], [], [kdFact (ex g d)]⟩] }
-- `KU(~x * ~y)` covers the factors of `~x * inv(~y)`: no case, for a deduction that forbids
-- such nodes only
#guard (forbiddenExpStep dhT true "n" (ms "a") (mul (fr "x") (fr "y")) g (mul (fr "x") (iv1 (fr "y")))
  (dexpF (mul (fr "x") (fr "y")) (mul (fr "x") (iv1 (fr "y"))))).map (·.length) == some 0
#guard (forbiddenExpStep dhT false "n" (ms "a") (mul (fr "x") (fr "y")) g (mul (fr "x") (iv1 (fr "y")))
  (dexpF (mul (fr "x") (fr "y")) (mul (fr "x") (iv1 (fr "y"))))).isNone
-- `KU(~x)` does not cover `~y`; a base with a fresh name or of sort msg is not forbidden
#guard (forbiddenExpStep dhT true "n" (ms "a") (fr "x") g (mul (fr "x") (fr "y"))
  (dexpF (fr "x") (mul (fr "x") (fr "y")))).isNone
#guard (forbiddenExpStep dhT true "n" (ms "a") (fr "x") (fr "k") (fr "x")
  { nodes := [⟨"n", .destr "_exp", [kdFact (ms "a"), kuFact (fr "x")], [], [kdFact (ex (fr "k") (fr "x"))]⟩] }).isNone
#guard NDSpec.dh.forbidExp && !NDSpec.std.forbidExp

/-! ## The whole chain: `Evidence.of_dh`, `checkS` for `NDSpec.dh`, `Holds`

  The theory `genT` (Diffie-Hellman and pairing) with the rule
  `Exp: [ Fr(~k) ] --[ Gen(~k) ]-> [ Out('g'^~k) ]` and the lemma
  `gen_self: All k #i. Gen(k) @ #i ==> Ex #j. Gen(k) @ #j`, certified by a hand-written tree:
  open the negation, instantiate `∀ #j` with `#i`, which leaves false. Every hypothesis of
  `Evidence.of_dh` is proven by the kernel (`decide +kernel`, `cbv`); the check of the
  certificate (`checkS … NDSpec.dh`) is evaluated by `#guard` only: the kernel does not
  evaluate the checker (`cbv` stops at a decidable membership after 300 s and 19 GB), and
  proofs here use no `native_decide`. So `genSelf_holds` takes the check as its hypothesis. -/

namespace Chain

open Tamarin.Cert.Algebra Tamarin.Cert.NormalForm

private def km : TheoryTerm := .var ⟨"k", .msg⟩
private def gen (t : TimepointVar) : GAtom := .action ⟨"Gen", false, [km]⟩ t

/-- `Exp: [ Fr(~k) ] --[ Gen(~k) ]-> [ Out('g'^~k) ]`. -/
def expRule : Rule := ⟨"Exp", [fact "Fr" [fr "k"]], [fact "Gen" [fr "k"]], [fact "Out" [ex (.pub "g") (fr "k")]]⟩
/-- `gen_self: All k #i. Gen(k) @ #i ==> Ex #j. Gen(k) @ #j`. -/
def genSelf : Lemma where
  name := "gen_self"
  traceQuantifier := .allTraces
  formula := .all (.msg ⟨"k", .msg⟩) (.all (.time ⟨"i"⟩)
    (.imp (.action ⟨"Gen", false, [km]⟩ ⟨"i"⟩) (.ex (.time ⟨"j"⟩) (.action ⟨"Gen", false, [km]⟩ ⟨"j"⟩))))
def genT : Theory := ⟨Signature.diffieHellman.merge Signature.pairing, [expRule], [], [genSelf]⟩

def genFams : List (List TamarinAlgebra.Api.Subst) := eval_lit% (variantFamilies genT 100).getD []
/-- The variants of `Exp`: the rule itself. -/
def genV : List Rule := (checkVariants genT 100000 100 genFams).getD []

/-- The negation of the lemma, as `convert` gives it, and the certificate. -/
def inner : GF := .guarded .all [.time ⟨"j"⟩] [gen ⟨"j"⟩] (.disj [])
def neg : GF := .guarded .ex [.msg ⟨"k", .msg⟩, .time ⟨"i"⟩] [gen ⟨"i"⟩] inner
def cert : Cert :=
  .step (.ex neg [.msg ⟨"k", .msg⟩, .time ⟨"i"⟩])
    [.step (.all inner [] [(⟨"j"⟩, ⟨"i"⟩)]) [.step (.disj (.disj [])) []]]

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option cbv.maxSteps 50000000

theorem conv : convert 100 true genSelf.formula = some neg := by cbv
theorem dhOk : sigDHB genT.sig = true := by decide +kernel
theorem rulesOk : genT.rules.all (Rule.inFragment genT.sig) = true := by decide +kernel
theorem pairOk : pairingOk genT.sig = true := by decide +kernel
theorem groundOk : groundRhsOk genT.sig = true := by decide +kernel
theorem chk : sigChecks genT.sig 100000 = true := by decide +kernel
theorem checkedV : (checkVariants genT 100000 100 genFams).isSome = true := by
  rw [← checkVariantsK_eq]
  decide +kernel
theorem V_eq : checkVariants genT 100000 100 genFams = some genV := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp checkedV
  simp [genV, hv]
theorem facOk : factorRestricted genV = true := by decide +kernel

-- the certificate checks for Diffie-Hellman's deduction (and for the standard rules)
#guard checkS (hybridUnifier genT.sig) (genT.withRules genV) [] [] cert (.ofGFs [neg]) NDSpec.dh
#guard checkS (hybridUnifier genT.sig) (genT.withRules genV) [] [] cert (.ofGFs [neg])
#guard genV.length == 1

/-- **The theory-wide evidence for Diffie-Hellman**, every hypothesis by the kernel. -/
theorem E {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] [Nonempty FN]
    (hci : ConstInj PN) : Evidence FN PN genT genV (hybridUnifier genT.sig) NDSpec.dh :=
  Evidence.of_dh dhOk chk rulesOk (by decide)
    (variantsComplete_of_check (SigDH.of_check dhOk).alg.nat hci V_eq) facOk pairOk groundOk hci

/-- **`gen_self` holds**, from the check of its certificate for `NDSpec.dh`: the graph result
    (`Evidence.no_of_checkS`) and the trace claim (`Evidence.holds`), with no normal-form
    hypothesis. -/
theorem genSelf_holds {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] [Nonempty FN]
    (hci : ConstInj PN)
    (hcheck : checkS (hybridUnifier genT.sig) (genT.withRules genV) [] [] cert (.ofGFs [neg])
      NDSpec.dh = true) :
    Holds FN PN genT genSelf :=
  (E hci).holds rfl (by decide)
    ((E hci).no_of_checkS (sextra := []) (extra := []) conv (fun _ h => nomatch h) (fun _ h => nomatch h) [] cert hcheck)

end Chain

end CertDH
