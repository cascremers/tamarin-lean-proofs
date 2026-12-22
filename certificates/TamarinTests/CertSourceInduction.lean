/- An earlier instance of a source may be used to eliminate a case
   only after checking the strict order and every resulting branch. -/
import TamarinCert.Builder

set_option autoImplicit false

namespace CertSourceInduction
open Tamarin.Semantics Tamarin.Cert

private def token : Fact TheoryTerm := ⟨"Token", false, []⟩
private def T : Theory := {
  sig := Signature.pairing
  rules := [⟨"Forward", [token], [], [token]⟩]
  restrictions := []
  lemmas := [] }
private def i : TimepointVar := ⟨"i"⟩
private def j : TimepointVar := ⟨"j"⟩
private def k : TimepointVar := ⟨"k"⟩
private def cut : SourceCut :=
  ⟨0, { src := 0, fact := token, node := j, μ := [], rens := [] }, []⟩

-- A forwarding rule cannot supply a token without an earlier token.
-- There is no base case, so the goal has no possible supplier.
private def loopSource : SrcCert := {
  kind := .prem, fact := token, tp := i
  cases := [{ rule := 0, idx := 0, node := j, ren := [] }]
  trees := [.leaf ()] }
private def casesFor (t : Theory) (d : SrcCert) : Option Nat :=
  (d.source synUnifier t (Tabs.of .std t) [] []).map (·.cases.length)

#guard casesFor T loopSource == some 1
#guard casesFor T { loopSource with cuts := [cut] } == some 0
#guard casesFor T { loopSource with cuts := [{ cut with index := 1 }] } == none
#guard casesFor T { loopSource with cuts := [{ cut with app.src := 1 }] } == none
#guard casesFor T { loopSource with cuts := [{ cut with app.node := i }] } == none
-- Adding a base case invalidates the original derivation and prevents
-- eliminating the recursive case without accounting for that supplier.
private def seeded := { T with rules := T.rules ++ [(⟨"Seed", [], [], [token]⟩ : Rule)] }
#guard casesFor seeded { loopSource with cuts := [cut] } == none
private def withSeed := { loopSource with
  cases := loopSource.cases ++ [({ rule := 1, idx := 0, node := k, ren := [] } : RuleCase)]
  trees := [.leaf (), .leaf ()] }
#guard casesFor seeded withSeed == some 2
#guard casesFor seeded { withSeed with cuts := [cut] } == none

-- Test the refinement on action cases directly. The order has to reach
-- the original goal at the head of the interface.
private def earlier : System := { formulas := [.ato (.action token j)], less := [(j,i)],
                                   iface := ⟨[], [i]⟩ }
private def impossible : System := { formulas := [gfalse], iface := ⟨[], [j]⟩ }
private def test (s : System) (c : SourceCut) (other : List System := []) : Option Nat :=
  let raw : Source := ⟨.act, token, i, (s :: other).map (·, 0)⟩
  (Source.refine synUnifier T (Tabs.of .std T) [c] raw).map (·.cases.length)

#guard test earlier cut == some 0
#guard test { earlier with less := [] } cut == none
#guard test { earlier with less := [(i,j)] } cut == none
#guard test { earlier with iface.tps := [k,i] } cut == none
#guard test { earlier with iface.tps := [] } cut == none
#guard test { earlier with formulas := [] } cut == none
#guard test { earlier with formulas := [.ato (.action token i)] } { cut with app.node := i } == none

private def closeFalse : Cert := .step (.disj gfalse) []
private def branch := { cut with app.rens := [{}], closed := [closeFalse] }
#guard test earlier branch [impossible] == some 1
#guard test earlier branch [{ impossible with formulas := [] }] == none
#guard test earlier { branch with closed := [] } [impossible] == none
#guard test earlier { branch with closed := [closeFalse, closeFalse] } [impossible] == none
#guard test earlier { branch with closed := [.step (.source cut.app) []] } [impossible] == none

open Tamarin.Cert.Builder

-- A previously certified source can apply to an earlier protocol action
-- or premise. The first candidate can fit but leave a live case. Changing
-- the order of the sources must not change which proof is discovered.
private def discover (kind : GKind) (reverse ordered : Bool) : Bool := Id.run do
  let b := benvOf T false false
  let event (u : TheoryTerm) : Fact TheoryTerm := ⟨"Label", false, [u]⟩
  let a := event (.pub "a")
  let kd : Fact TheoryTerm := ⟨"KD",true,[.pub "k"]⟩
  let g : System := {
    nodes := [⟨k,.irecv,[],[],[kd]⟩, ⟨i,.coerce,[kd],[],[]⟩,
              ⟨j,.proto "Receive", if kind == .prem then [token,a] else [],[],[]⟩]
    formulas := if kind == .act then [.ato (.action a j)] else []
    chains := [((k,0),(i,0))]
    less := if ordered then [(j,i)] else [(i,j)]
    iface := ⟨[.pub "a"],[i]⟩ }
  let source (label : String) : Source :=
    let tp := if kind == .act then [i] else [i,k]
    let branch : System := { iface := ⟨[.pub label],tp⟩ }
    ⟨kind, event (.var ⟨"x",.msg⟩), i, [(branch,0)]⟩
  let sources := if reverse then [source "b", source "a"] else [source "a", source "b"]
  let tab := sources.zipIdx.map fun (s,n) => (⟨n,n,s,[]⟩ : SrcEntry)
  let kept := source "b"
  let root : Ctx := match kind with
    | .act => { rootAction := some kept.fact }
    | .prem => { rootPrem := some (i,0,kept.fact) }
  -- Defer induction only if no checked source already closes the goal.
  let .ok deferred := (earlierChain T root g).run b |>.run' {} | return false
  let .ok (result, state) := (earlierChain T {root with tab} g).run b |>.run {} | return false
  if !ordered then return result.isNone && deferred.isNone && state.extraRefs.isEmpty
  let some (.leaf leaf) := deferred | return false
  if !leaf.cut then return false
  let .ok c := (cutEarlierSource T kept g 0).run b |>.run' {} | return false
  if !c.check b.U T b.tabs { kept with cases := (g,0) :: kept.cases } kept then return false
  if state.extraRefs != [if reverse then 0 else 1] then return false
  let some tree := result.bind BTree.open | return false
  let some [] := leavesWith (Step.applyU b.U T b.tabs sources) tree g | return false
  return true

#guard discover .act false true
#guard discover .act true true
#guard discover .prem false true
#guard discover .prem true true
#guard discover .act false false
#guard discover .prem true false

end CertSourceInduction
