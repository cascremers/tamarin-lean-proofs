/- Tests for the bilinear extension of the normal-deduction theorem. -/
import TamarinCertCore.DH.Realisation
import TamarinCert.Builder

set_option autoImplicit false

namespace CertBP

open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.DH Tamarin.Cert.Builder

private def bp := Signature.bilinearPairing.merge Signature.pairing
private def T : Theory := { sig := bp, rules := [], restrictions := [], lemmas := [] }

#guard sigDHB bp
#guard sigDHB (bp.merge Signature.signing)
#guard sigDHB { bp with multiset := true }
#guard !sigDHB { bp with dh := false }
#guard !sigDHB { bp with funs := bp.funs.filter (·.name != "exp") }
#guard !sigDHB { bp with funs := bp.funs.filter (·.name != "pmult") }
#guard !sigDHB { bp with funs := ⟨"em", 1, false⟩ :: bp.funs }
#guard !sigDHB { bp with rules := ⟨.app "pmult" [.var 0, .var 1], .var 1⟩ :: bp.rules }
#guard (BP.rules Signature.diffieHellman).isEmpty
#guard (BP.rules bp).length == 72
#guard BP.scalarRows.length == 45
#guard BP.pairRows.length == 26
#guard dhNoEdge (.destr "_pmult") (.destr "_pmult")
#guard dhNoEdge (.destr "_pmult") (.destr "_em")
#guard !dhNoEdge (.destr "_em") (.destr "_exp")
#guard !dhNoEdge (.destr "_em") (.destr "_pmult")
#guard !dhNoEdge (.destr "_pmult") (.constr "em")
#guard BP.scalarRows.any (·.out.isNone)
#guard BP.scalarRows.any (·.out.isSome)

private def x : TheoryTerm := .var ⟨"x", .msg⟩
private def y : TheoryTerm := .var ⟨"y", .msg⟩
private def z : TheoryTerm := .var ⟨"z", .msg⟩
private def point := BP.point x y
private def fact (name : String) (t : TheoryTerm) : Tamarin.Semantics.Fact TheoryTerm :=
  ⟨name, false, [t]⟩
private def reveal (t : TheoryTerm) : Rule :=
  ⟨"R", [fact "In" point], [], [fact "Out" t]⟩

-- Scaling hides the scalar only. A pairing still exposes both inputs.
#guard !(reveal x).factorRestrictedB true
#guard (reveal y).factorRestrictedB true
#guard !(reveal (BP.pairing y x)).factorRestrictedB true
#guard (reveal (BP.point (ml [x,z]) y)).factorRestrictedB true
#guard !(reveal (BP.point y (ml [x,z]))).factorRestrictedB true

-- Without the pairing builtin these ordinary user-declared symbols
-- retain all arguments. An equation may destructure them.
private def ordinary (f : FunctionSymbolName) : Signature :=
  (Signature.pairing.merge Signature.diffieHellman).merge
    { funs := [⟨f, 3, false⟩, ⟨"open", 1, false⟩]
      rules := [⟨.app "open" [.app f [.var 0, .var 1, .var 2]], .var 0⟩] }

#guard sigDHB (ordinary "em")
#guard sigDHB (ordinary "pmult")
#guard destrSub NDSpec.dh { T with sig := ordinary "em" }
#guard destrSub NDSpec.dh { T with sig := ordinary "pmult" }
#guard (reveal x).factorRestrictedB
#guard !(reveal (BP.point (ml [x,z]) y)).factorRestrictedB

private def read (text : String) : Option TheoryTerm := do
  let j ← (Lean.Json.parse text).toOption
  ((decTerm j).run (benvOf T false false) |>.run' {}).toOption

#guard read r#"{"f":"EMap","k":"c-builtin","a":[{"c":"p","t":"pub"},{"c":"q","t":"pub"}]}"# ==
  some (BP.pairing (.pub "p") (.pub "q"))
#guard (read r#"{"f":"EMap","k":"c-builtin","a":[]}"#).isNone
#guard (read r#"{"f":"unknown","k":"c-builtin","a":[{"c":"p","t":"pub"},{"c":"q","t":"pub"}]}"#).isNone

-- Commutativity without associativity. An inner pairing must stay intact.
private def e := BP.pairing
private def p : TheoryTerm := .pub "p"
private def q : TheoryTerm := .pub "q"
private def r : TheoryTerm := .pub "r"
#guard ntOfTerm (acOf T) [] (e p q) == ntOfTerm (acOf T) [] (e q p)
#guard ntOfTerm (acOf T) [] (e p (e q r)) != ntOfTerm (acOf T) [] (e (e p q) r)
#guard (imageMatch (acOf T) [(e p (e q r), e (e r q) p)]).isSome
#guard (imageMatch (acOf T) [(e p (e q r), e (e p q) r)]).isNone

-- The shared variable in a later fact fixes the first pairing's order.
private def pairFact (a b : TheoryTerm) := fact "Test" (e a b)
#guard (arrangeFacts (acOf T) [pairFact x y, pairFact y z] [pairFact q p, pairFact q r]).isSome
#guard (arrangeFacts (acOf T) [pairFact x y, pairFact y z] [pairFact q p, pairFact r r]).isNone
#guard (arrangeFacts [] [pairFact x y, pairFact y z] [pairFact q p, pairFact q r]).isNone
#guard (arrangeFacts (acOf T) [pairFact p (e q r)] [pairFact (e p q) r]).isNone

-- A sibling can permute the prover's set of top-level formulas, but
-- a formula cannot disappear or be silently replaced.
private def ga : GF := .ato (.eq x p)
private def gb : GF := .ato (.eq x q)
private def siblings (gs : List GF) : Bool :=
  (sameAsStep (sigSyms bp) [(1,0,[])] [{ formulas := [ga,gb] }, { formulas := gs }]).isSome
#guard siblings [gb,ga]
#guard !siblings [ga]
#guard !siblings [ga,ga]
#guard !siblings [ga,gb,.ato (.eq x r)]

-- A down-chain from a scaled point may yield a power or a pairing.
-- Permuting the two arguments of the pairing cannot expose just one.
#guard destrSub NDSpec.dh T
#guard !destrSub { NDSpec.dh with hidden := [("exp",1), ("pmult",0), ("em",0)] } T
#guard !destrSub { NDSpec.dh with hidden := [("exp",1), ("pmult",0)] } T
#guard reachableRoot NDSpec.dh.hidden (.fn "em") (.fn "pmult")
#guard reachableRoot NDSpec.dh.hidden (.fn "exp") (.fn "pmult")
#guard !reachableRoot NDSpec.dh.hidden (.fn "pmult") (.fn "em")
#guard !reachableRoot NDSpec.dh.hidden (.fn "pair") (.fn "pmult")
#guard !reachableRoot NDSpec.std.hidden (.fn "em") (.fn "pmult")

-- Tamarin's point-first constructor and the two corresponding KU events.
private def aligned (premises : List (Tamarin.Semantics.Fact TheoryTerm)) (k : Nat) :
    Option (Bool × Nat × Nat) := do
  let r : TRule := ⟨"c_pmult", "constr:pmult", premises, [], [kuFact point], none⟩
  let event := fun (i n : Nat) => Lean.Json.mkObj
    [("ev", "exploitKU"), ("id", Lean.toJson i), ("prem", Lean.toJson n)]
  let (r', [a,b]) ← ((alignScale T r (Lean.toJson 3) [event 3 k,event 5 0]).run
    (benvOf T false false) |>.run' {}).toOption | none
  return (r'.premises == [kuFact x, kuFact y],
    ← (a.getObjValAs? Nat "prem").toOption, ← (b.getObjValAs? Nat "prem").toOption)

#guard aligned [kuFact y, kuFact x] 0 == some (true,1,0)
#guard aligned [kuFact y, kuFact x] 1 == some (true,0,0)
#guard aligned [kuFact x, kuFact y] 1 == some (true,1,0)
#guard (aligned [kuFact y, kuFact x] 2).isNone

-- A public point and known output scalar make a down-scaling redundant.
private def i : TimepointVar := ⟨"i"⟩
private def j : TimepointVar := ⟨"j"⟩
private def scaleCase (a b c d : TheoryTerm) : System :=
  { nodes := [⟨i, .destr "_pmult", [kdFact a,kuFact b], [], [kdFact (BP.point d c)]⟩] }
#guard (forbiddenBPStep T true true i point x p x (scaleCase point x p x)).isSome
#guard (forbiddenBPStep T true true i point x y x (scaleCase point x y x)).isNone
#guard (forbiddenBPStep T true true i point x p z (scaleCase point x p z)).isNone
#guard (forbiddenBPStep T false true i point x p x (scaleCase point x p x)).isNone

-- A KU action must precede the exponentiation. An unordered or later action
-- cannot justify the contradiction.
private def pairCase : System :=
  { nodes := [⟨i, .destr "_exp", [kdFact point, kuFact x], [], [kdFact (.app "exp" [e p y,x])]⟩]
    formulas := [.ato (.action (kuAct y) j)]
    less := [(j,i)] }
private def closePair := forbiddenBPStep T true true i point x (e p y) x
#guard (closePair pairCase).isSome
#guard knownBeforeB T pairCase i (.app "pair" [p,q])
#guard !knownBeforeB T pairCase i (.app "private" [p,q])
#guard (closePair { pairCase with less := [] }).isNone
#guard (closePair { pairCase with less := [(i,j)] }).isNone
#guard (closePair { pairCase with formulas := [] }).isNone
#guard (forbiddenBPStep T true false i point x (e p y) x pairCase).isNone

-- Tamarin absorbs the other factors into an extra variable when two
-- inverses form a redex. The Lean rule still applies to that pair alone.
private def invX : TheoryTerm := iv (.var ⟨"a",.fresh⟩)
private def redexTerm := ml [x, invX, y, iv z]
private def redexNode : Node := ⟨i,.destr "_em",[kdFact point,kdFact (BP.point redexTerm p)],[],[]⟩
private def acceptedRedex : Bool := Id.run do
  let some (.nonNormal k t r σ) := redexAt T i redexTerm | return false
  let some [] := nonNormalStep T k t r σ { nodes := [redexNode] } | return false
  return true
#guard acceptedRedex
#guard (redexAt T i (ml [x,invX,y,z])).isNone

-- A member may reverse a pairing when concrete arguments are ordered
-- differently after substitution. It still has to agree at every position.
private def pat (a b : TheoryTerm) : NRule :=
  ⟨.proto "Test", ⟨"Test", [fact "F" a], [pairFact a b], []⟩⟩
private def oriented : NRule :=
  ⟨.proto "Test", ⟨"Test", [fact "F" p], [pairFact q p], []⟩⟩
private def inst : Subst := [(⟨"x", .msg⟩, p), (⟨"y", .msg⟩, q)]
#guard memberOk T [oriented] (pat x y) (0,inst)
#guard !memberOk T [oriented] (pat y x) (0,inst)
#guard !memberOk T [oriented] (pat x z) (0,inst)
#guard !memberOk { T with sig := ordinary "em" } [oriented] (pat x y) (0,inst)

-- A second premise using the consumer's own fresh value is impossible.
private def nonce : Var := ⟨"nonce", .fresh⟩
private def conflict (t : TheoryTerm) : System :=
  { nodes := [⟨i, .proto "Seen", [frFact (.var nonce), fact "In" (e p t)], [], []⟩] }
private def clash (wf : Bool) (t : TheoryTerm) :=
  freshOrderStep synUnifier wf i i nonce [] (conflict t)
#guard (clash true (.var nonce)).any List.isEmpty
#guard (clash false (.var nonce)).isNone
#guard (clash true x).isNone
#guard !freshConflict [frFact (.var nonce)] nonce
#guard !freshConflict [frFact (.var nonce), frFact (.var nonce)] nonce

-- A scaling on either pairing operand gives a non-normal term. The
-- checker validates the exported rewrite and its node occurrence.
private def emRedex (t : TheoryTerm) : Bool := Id.run do
  let Γ : System := { nodes := [⟨i,.destr "_em",[kdFact t],[],[]⟩] }
  let some (.nonNormal k u r σ) := findRedex T Γ | return false
  let some [] := nonNormalStep T k u r σ Γ | return false
  return true
#guard emRedex (e (BP.point x p) q)
#guard emRedex (e q (BP.point x p))
#guard !emRedex (e p q)

-- Only one of these variants matches syntactically. Both are needed
-- for a complete action case split.
private def variantA := (pat p q).rule
private def variantB : Rule := { variantA with premises := [fact "F" q] }
private def both : Theory := { T with rules := [variantA, variantB] }
private def instanceRule : TRule :=
  ⟨"Test", "proto", (pat x y).rule.premises, (pat x y).rule.actions, [], none⟩
#guard Id.run do
  let .ok (c, _) := (ruleCaseOf both instanceRule 0 i).run (benvOf both false false) |>.run' {} | return false
  let some (_, ms) := c.abs | return false
  return ms.map Prod.fst == [0, 1] &&
    (actionCases (bU both) both (dgRules .dh both) (pairFact p q) i [c] {}).isSome

-- Identical operands admit just one distinct orientation.
#guard (arrangeFacts (acOf T) (List.replicate 16 (pairFact x y) ++ [pairFact p q])
  (List.replicate 16 (pairFact p p) ++ [pairFact r r])).isNone

-- Two suppliers may have received different master scalars. The source
-- must leave that possibility open. Only a concrete goal with the setup
-- uniqueness guard allows the builder to identify the two scalars here.
private def retainedPair : Bool := Id.run do
  let m : TheoryTerm := .var ⟨"m", .fresh⟩
  let n : TheoryTerm := .var ⟨"n", .fresh⟩
  let key (u : TheoryTerm) : Tamarin.Semantics.Fact TheoryTerm := ⟨"Key", true, [u]⟩
  let setup : Tamarin.Semantics.Fact TheoryTerm := ⟨"Setup", false, []⟩
  let theory := { T with rules := [⟨"Setup", [fact "Fr" m], [setup], [key m]⟩] }
  let b := benvOf theory false false
  let lhs : TheoryTerm := .app "exp" [e p y, .app "mult" [m, x]]
  let rhs : TheoryTerm := .app "exp" [e p y, x]
  let target : TheoryTerm := .app "exp" [z, .var ⟨"t", .msg⟩]
  let g : System := {
    nodes := [
      ⟨"e", .destr "_exp", [kdFact lhs, kuFact (.app "inv" [m])], [], [kdFact rhs]⟩,
      ⟨"p", .destr "_em", [kdFact (BP.point m p), kdFact (BP.point x y)], [], [kdFact lhs]⟩,
      ⟨"r", .irecv, [], [], [kdFact (BP.point n q)]⟩,
      ⟨"a", .proto "Request", [key m], [], []⟩,
      ⟨"b", .proto "Request", [key n], [], []⟩,
      ⟨"i", .coerce, [kdFact target], [], [kuFact target]⟩]
    chains := [(("r", 0), ("p", 1)), (("e", 0), ("i", 0))]
    iface := ⟨[target], ["i"]⟩ }
  let check := Step.applyU b.U theory b.tabs []
  let some tree := (closePairChain theory b g ("p", 1) 2).bind BTree.open | return false
  let some [leaf] := leavesWith check tree g | return false
  if (closePairSetup theory b leaf).isSome then return false
  let unique : GF := .guarded .all [.time "u", .time "v"] [.action setup "u", .action setup "v"]
    (.ato (.teq "u" "v"))
  let app := { leaf with formulas := [unique] }
  let some proof := (closePairSetup theory b app).bind BTree.open | return false
  let some [] := leavesWith check proof app | return false
  -- Distinct Fr suppliers must stay distinct until their consumers have
  -- been identified by the setup guard and their instances unified.
  let fresh : System := {
    nodes := [
      ⟨"a", .fresh, [], [], [frFact m]⟩, ⟨"b", .fresh, [], [], [frFact n]⟩,
      ⟨"i", .proto "Setup", [frFact m], [setup], [key m]⟩,
      ⟨"j", .proto "Setup", [frFact n], [setup], [key n]⟩]
    edges := [(("a", 0), ("i", 0)), (("b", 0), ("j", 0))] }
  let merge := Step.merge .fresh "a" "b"
  if (unifyFreshSuppliers theory b fresh "a" "b").isSome then return false
  let guarded := { fresh with formulas := [unique] }
  if (check merge guarded).isSome then return false
  let some (_, steps, _, _, _) := unifyFreshSuppliers theory b guarded "a" "b" | return false
  let mut system := guarded
  for step in steps ++ [merge] do
    let some [next] := check step system | return false
    system := next
  return true

#guard retainedPair

-- A linear, two-argument fact can supply a scalar. Both live producers
-- must survive, and the producer for a different label must be skipped.
private def setupBranches (reverse : Bool) (loop := false) : Bool := Id.run do
  let m : TheoryTerm := .var ⟨"m", .fresh⟩
  let key (label : TheoryTerm) : Tamarin.Semantics.Fact TheoryTerm := ⟨"Key", false, [label,m]⟩
  let supplier (name : String) (label : TheoryTerm) : Rule :=
    ⟨name, [frFact m], [], [key label]⟩
  let rules : List Rule := if loop then [⟨"Forward", [key p], [], [key p]⟩]
    else [supplier "Other" q, supplier "First" p, supplier "Second" p]
  let theory := { T with rules := if reverse then rules.reverse else rules }
  let b := benvOf theory false false
  let g : System := {
    nodes := [⟨"p", .destr "_em", [kdFact (BP.point m p), kdFact (BP.point m q)], [], []⟩,
              ⟨"i", .proto "Request", [key p], [], []⟩]
    iface := ⟨[.app "exp" [z,x]], ["i"]⟩ }
  let result := keepPairSetup theory b g
  if loop then return result.isNone
  let some tree := result.bind BTree.open | return false
  let some leaves := leavesWith (Step.applyU b.U theory b.tabs []) tree g | return false
  return leaves.length == 2 && ["First","Second"].all fun tag =>
    leaves.any (fun leaf => leaf.nodes.any (·.ref == .proto tag))

#guard setupBranches false
#guard setupBranches true
-- A self-supplying premise exhausts the search budget without a proof.
#guard setupBranches false true

-- A peer point from the same key supplies a different KU goal. Given
-- this synthetic source, the builder must discharge every case. Adding
-- one without a forbidden reveal makes the fallback inapplicable.
private def peerPoint (reverse extra : Bool) (scalar : TheoryTerm) (broad := false) : Bool := Id.run do
  let b := benvOf T false false
  let u := BP.point scalar r
  let f := kuAct u
  let power := kuAct (.app "exp" [e p q, ml [p,r]])
  let rev : Tamarin.Semantics.Fact TheoryTerm := ⟨"Reveal", false, []⟩
  let g : GF := .guarded .all [.time "j"] [.action rev "j"] (.disj [])
  let target : System := {
    nodes := [⟨"k", .proto "Key", [kuFact u], [], []⟩]
    formulas := [.ato (.action power "p"), .ato (.action f "q"), g] }
  let bare : System := { iface := ⟨[u], ["s"]⟩, nodes := [⟨"d", .proto "Other", [], [], []⟩] }
  let revealed := { bare with nodes := [⟨"n", .proto "Reveal", [], [rev], []⟩] }
  let cases := if extra then [revealed,bare] else [revealed]
  let other : System := { iface := ⟨[BP.point q r], ["s"]⟩ }
  let cases := if broad then List.replicate 128 other ++ cases else cases
  let src : Source := ⟨.act, kuAct (BP.point x r), "s", cases.map (·,0)⟩
  let stuck := { src with cases := List.replicate (if broad then 64 else 1) (bare,0) }
  let sources := if reverse then [src, stuck] else [stuck, src]
  let tab := sources.zipIdx.map fun (s,k) => (⟨k,k,s,[]⟩ : SrcEntry)
  let ctx : Ctx := { nodePruned := some [], tab }
  let .ok (result, state) := (closePeerPower T ctx target power).run b |>.run {} | return false
  if extra then return result.isNone && state.extraRefs.isEmpty && state.next == 0
  if state.extraRefs != [if reverse then 0 else 1] || state.next != 1 then return false
  let some proof := result | return false
  let some tree := proof.open | return false
  let some [] := leavesWith (Step.applyU b.U T b.tabs sources) tree target | return false
  return true

#guard peerPoint false false (ml [p,q])
#guard peerPoint true false (ml [p,q])
#guard peerPoint false false p
#guard peerPoint false true p
#guard peerPoint true true p

-- Most cases of a broad source have no unifier. A previous source with
-- live branches must leave enough work to check this one as well.
#guard peerPoint false false p true

end CertBP
