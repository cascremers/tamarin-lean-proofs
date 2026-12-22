/-
  Tests of the checker of Tamarin's proofs (`TamarinDyLean/Cert/`): unification, single steps, and a
  certificate written by hand.
-/
import TamarinCert
import TamarinTests.CertModels.Artificial

set_option autoImplicit false

namespace CertTests

open Tamarin.Semantics Tamarin.Cert CertModels

/-- Timepoint variables are written as strings in these tests. -/
local instance : Coe String TimepointVar := ⟨fun s => ⟨s⟩⟩
/-- The timepoint variable of a name, where no type is expected. -/
abbrev tp (s : String) : TimepointVar := ⟨s⟩

def x : TheoryTerm := .var ⟨"x", .msg⟩
def y : TheoryTerm := .var ⟨"y", .msg⟩
def n : TheoryTerm := .var ⟨"n", .fresh⟩
def m : TheoryTerm := .var ⟨"m", .fresh⟩
def p : TheoryTerm := .var ⟨"p", .pub⟩
def senc (a b : TheoryTerm) : TheoryTerm := .app "senc" [a, b]

def ok? : URes → Bool | .ok _ => true | _ => false
def fail? : URes → Bool | .fail => true | _ => false
def substOf : URes → Subst | .ok σ => σ | _ => []

-- `St(S, k) ▷ St(x, k')` style: decomposition and binding
#guard ok? (unify [(senc x n, senc (senc y m) m)])
-- the unifier makes both sides equal
#guard let σ := substOf (unify [(senc x n, senc (senc y m) m)])
       (senc x n).csubst σ == (senc (senc y m) m).csubst σ
-- the occurs check
#guard fail? (unify [(x, senc x n)])
-- sorts: a fresh variable is not a public constant, a pair, or a public variable
#guard fail? (unify [(n, .pub "c")])
#guard fail? (unify [(n, senc x y)])
#guard fail? (unify [(n, p)])
-- a message variable takes a fresh one (the more general variable is bound)
#guard ok? (unify [(n, x)]) && (substOf (unify [(n, x)])).app ⟨"x", .msg⟩ == n
-- a public variable takes a constant
#guard ok? (unify [(p, .pub "c")])
-- distinct constants and symbols clash
#guard fail? (unify [(.pub "a", .pub "b")])
#guard fail? (unify [(.app "f" [x], .app "g" [x])])
#guard fail? (unify [(.app "f" [x], .app "f" [x, y])])
-- a solved form: after `x ↦ senc(y, n)`, the second equation is checked under it
#guard fail? (unify [(x, senc y n), (x, senc y m), (m, p)])

-- the attacker's rules, named as Tamarin names them
def sigArtificial : Tamarin.Semantics.Signature :=
  Tamarin.Semantics.Signature.pairing.merge Tamarin.Semantics.Signature.symmetricEncryption
#guard (ndRules sigArtificial).map (·.rule.name) ==
  ["coerce", "pub", "fresh", "isend", "irecv", "c_pair", "c_fst", "c_snd", "c_senc", "c_sdec",
   "d_0_fst", "d_0_snd", "d_0_sdec"]
-- [Schmidt] Example 3.16: `f(g(e(x1, x2)), x2) → x1` needs two destruction rules
def sigOdd : Tamarin.Semantics.Signature :=
  { funs := [⟨"f", 2, false⟩, ⟨"g", 1, false⟩, ⟨"e", 2, false⟩],
    rules := [⟨.app "f" [.app "g" [.app "e" [.var 1, .var 2]], .var 2], .var 1⟩] }
#guard ((ndRules sigOdd).filter (·.rule.name.startsWith "d")).map (·.rule.name) ==
  ["d_0_f", "d_0_0_f_g"]
-- a private function symbol stops the destruction rules
#guard ((ndRules { sigOdd with funs := [⟨"f", 2, true⟩, ⟨"g", 1, false⟩, ⟨"e", 2, false⟩] }).filter
  (·.rule.name.startsWith "d")).isEmpty

-- A private compound result must be returned whole by destruction.
private def eResult (a b : Nat) : EquationTerm := .app "e" [.var a, .var b]
private def sigResult (u v r : EquationTerm) : Signature :=
  { funs := [⟨"f", 2, false⟩, ⟨"g", 1, false⟩, ⟨"e", 2, true⟩]
    rules := [⟨.app "f" [u, v], r⟩] }
private def boxed : EquationTerm := .app "g" [eResult 1 2]
private def extract : Signature := sigResult boxed (.var 2) (eResult 1 2)
private def destructions (sig : Signature) : List NRule :=
  (ndRules sig).filter (·.rule.name.startsWith "d_")
#guard sigCertOk extract && sigCertBOk extract
#guard !(ndRules extract).any (·.rule.name == "c_e")
#guard (destructions extract).map (fun r => (r.rule.name, r.rule.premises, r.rule.conclusions)) ==
  [("d_0_f", [kdFact boxed.toTerm, kuFact (EquationTerm.toTerm (.var 2))],
    [kdFact (eResult 1 2).toTerm])]
-- An immediate argument and an available sibling already have KU.
#guard (destructions (sigResult (eResult 1 2) (.var 2) (eResult 1 2))).isEmpty
#guard (destructions (sigResult boxed (eResult 1 2) (eResult 1 2))).isEmpty
-- A rebuilt constructor result uses the algebra checker's additional reduction rule.
#guard !sigCertOk (sigResult boxed (.var 2) (eResult 2 1))
#guard sigCertBOk (sigResult boxed (.var 2) (eResult 2 1))
-- A proper subterm that uses an AC symbol still violates the avoidance condition.
private def acResult : Signature :=
  let u : EquationTerm := .app "union" [.var 1, .var 2]
  Signature.multisets.merge (sigResult (.app "g" [u]) (.var 2) u)
#guard acResult.subtermConvergent && !rulesAvoid acResult && !sigCertBOk acResult

-- the guarded form of the negated `Keys_must_be_revealed` is Tamarin's:
-- "∃ k S #i. (Fin( S, k ) @ #i) ∧ ∀ #j. (Rev( k ) @ #j) ⇒ ¬(#j < #i)"
def kT : TheoryTerm := .var ⟨"k", .msg⟩
def sT : TheoryTerm := .var ⟨"S", .msg⟩
def keysRevealed : Formula :=
  .all (.msg ⟨"k", .msg⟩) (.all (.msg ⟨"S", .msg⟩) (.all (.time "i")
    (.imp (.action ⟨"Fin", false, [sT, kT]⟩ "i")
      (.ex (.time "j") (.and (.action ⟨"Rev", false, [kT]⟩ "j") (.tless "j" "i"))))))
#guard convert 100 true keysRevealed ==
  some (.guarded .ex [.msg ⟨"k", .msg⟩, .msg ⟨"S", .msg⟩, .time "i"]
    [.action ⟨"Fin", false, [sT, kT]⟩ "i"]
    (.guarded .all [.time "j"] [.action ⟨"Rev", false, [kT]⟩ "j"] (gnotAtom (.less "j" "i"))))

-- the formula steps on this system: open the existential, instantiate the universal with
-- a `Rev` action at `#r` before `#i`, and conclude with the empty disjunction
def finAt : GF := .ato (.action ⟨"Fin", false, [sT, kT]⟩ "i")
def revAll : GF :=
  .guarded .all [.time "j"] [.action ⟨"Rev", false, [kT]⟩ "j"] (gnotAtom (.less "j" "i"))
def keysNeg : GF :=
  .guarded .ex [.msg ⟨"k", .msg⟩, .msg ⟨"S", .msg⟩, .time "i"]
    [.action ⟨"Fin", false, [sT, kT]⟩ "i"] revAll
def formulasOf (r : Option (List System)) : Option (List (List GF)) := r.map (·.map (·.formulas))

#guard formulasOf (exStep keysNeg [.msg ⟨"k", .msg⟩, .msg ⟨"S", .msg⟩, .time "i"] (.ofGFs [keysNeg])) ==
  some [[finAt, revAll]]
-- with other names, as Tamarin might choose them
#guard formulasOf (exStep keysNeg [.msg ⟨"k.1", .msg⟩, .msg ⟨"S", .msg⟩, .time "i.1"] (.ofGFs [keysNeg])) ==
  some [[.ato (.action ⟨"Fin", false, [sT, .var ⟨"k.1", .msg⟩]⟩ "i.1"),
    .guarded .all [.time "j"] [.action ⟨"Rev", false, [.var ⟨"k.1", .msg⟩]⟩ "j"]
      (gnotAtom (.less "j" "i.1"))]]
-- names must be fresh, of the same sorts, and distinct
#guard (exStep keysNeg [.msg ⟨"k", .msg⟩, .msg ⟨"S", .msg⟩, .time "i"]
  { formulas := [keysNeg, finAt] }).isNone
#guard (exStep keysNeg [.msg ⟨"k", .fresh⟩, .msg ⟨"S", .msg⟩, .time "i"] (.ofGFs [keysNeg])).isNone
#guard (exStep keysNeg [.msg ⟨"k", .msg⟩, .msg ⟨"k", .msg⟩, .time "i"] (.ofGFs [keysNeg])).isNone

def revAt : GF := .ato (.action ⟨"Rev", false, [kT]⟩ "r")
def sys1 : System := { formulas := [finAt, revAll, revAt], less := [("r", "v"), ("v", "i")] }
#guard formulasOf (allStep Artificial.deep revAll [] [("j", "r")] sys1) ==
  some [[gnotAtom (.less "r" "i"), finAt, revAll, revAt]]
-- the guard must hold
#guard (allStep Artificial.deep revAll [] [("j", "s")] sys1).isNone
-- `#r < #i` follows from `#r < #v < #i`: the instance is false, which leaves no case
def sys2 : System := { sys1 with formulas := [gnotAtom (.less "r" "i"), gnotAtom (.less "i" "r")] }
#guard formulasOf (allStep Artificial.deep (gnotAtom (.less "r" "i")) [] [] sys2) ==
  some [[gfalse, gnotAtom (.less "r" "i"), gnotAtom (.less "i" "r")]]
#guard formulasOf (disjStep gfalse { formulas := [gfalse] }) == some []
#guard (allStep Artificial.deep (gnotAtom (.less "i" "r")) [] [] sys2).isNone

-- the node steps on the same system, in the theory of `Artificial.spthy`: the action
-- `Fin(S, k) @ i` has one case, `Step2` (rule 1, action 0), whose rule variables are bound
-- to the system's; its premise `St(S, k)` has one case, `Step1`; its premise `In(S)` one,
-- `ISend` (rule 7 of `dgRules`), whose `KU(S)` premise gives `KU(S) @ vk` with `vk < j2`
def vMsg (s : String) : Var := ⟨s, .msg⟩
def finAct : Tamarin.Semantics.Fact TheoryTerm := ⟨"Fin", false, [sT, kT]⟩
def sysKeys : System := { formulas := [finAt, revAll] }
def nodesOf (r : Option (List System)) :
    Option (List (List (String × List (Tamarin.Semantics.Fact TheoryTerm) × List (Tamarin.Semantics.Fact TheoryTerm)))) :=
  r.map (·.map (·.nodes.map (fun n => (n.id.name, n.premises, n.conclusions))))
def afterFin : Option (List System) :=
  actionStep synUnifier Artificial.deep (dgRules .std Artificial.deep) finAct "i"
    [{ rule := 1, idx := 0, ren := [(vMsg "x", vMsg "x.1"), (vMsg "k", vMsg "k.1")] }] sysKeys
#guard nodesOf afterFin ==
  some [[("i", [⟨"St", false, [sT, kT]⟩, ⟨"In", false, [sT]⟩], [])]]
-- a case that the certificate omits must fail to unify: `Fin` has no other source
#guard (actionStep synUnifier Artificial.deep (dgRules .std Artificial.deep) finAct "i" [] sysKeys).isNone
-- names must be fresh
#guard (actionStep synUnifier Artificial.deep (dgRules .std Artificial.deep) finAct "i"
    [{ rule := 1, idx := 0, ren := [(vMsg "x", vMsg "S"), (vMsg "k", vMsg "k.1")] }] sysKeys).isNone
def sysFin : System := (afterFin.getD []).headD {}
def afterSt : Option (List System) :=
  premiseStep synUnifier Artificial.deep (dgRules .std Artificial.deep) "i" 0
    [{ rule := 0, idx := 0, node := "j", ren := [(vMsg "x", vMsg "x.2"), (vMsg "k", vMsg "k.2")] }]
    sysFin
#guard nodesOf afterSt ==
  some [[("j", [⟨"Fr", false, [sT]⟩, ⟨"Fr", false, [kT]⟩],
           [⟨"St", false, [sT, kT]⟩, ⟨"Out", false, [senc sT kT]⟩, ⟨"Key", false, [kT]⟩]),
         ("i", [⟨"St", false, [sT, kT]⟩, ⟨"In", false, [sT]⟩], [])]]
#guard (afterSt.map (·.map (·.edges))) == some [[((tp "j", 0), (tp "i", 0))]]
def afterIn : Option (List System) :=
  premiseStep synUnifier Artificial.deep (dgRules .std Artificial.deep) "i" 1
    [{ rule := 7, idx := 0, node := "j2", ren := [(vMsg "x", vMsg "x.3")] }] sysFin
#guard nodesOf afterIn ==
  some [[("j2", [⟨"KU", true, [sT]⟩], [⟨"In", false, [sT]⟩]),
         ("i", [⟨"St", false, [sT, kT]⟩, ⟨"In", false, [sT]⟩], [])]]
def sysIn : System := (afterIn.getD []).headD {}
#guard (kuPremiseStep (kuConcsActs .std Artificial.deep) "j2" 0 "vk" sysIn).map
    (·.map (fun Γ => (Γ.formulas.take 1, Γ.less))) ==
  some [([GF.ato (.action ⟨"KU", false, [sT]⟩ "vk")], [(tp "vk", tp "j2")])]
-- the node variable must be fresh
#guard (kuPremiseStep (kuConcsActs .std Artificial.deep) "j2" 0 "i" sysIn).isNone

-- equations: `senc(x, n) = senc(y, m)` binds `x` and `n`; `senc(x, n) = x` has no case
#guard (eqStep synUnifier Artificial.deep (senc x n) (senc y m)
    { formulas := [.ato (.eq (senc x n) (senc y m)), .ato (.action ⟨"A", false, [x, n]⟩ "i")] }).map
    (·.map (·.formulas)) ==
  some [[.ato (.action ⟨"A", false, [y, m]⟩ "i")]]
#guard (eqStep synUnifier Artificial.deep (senc x n) x { formulas := [.ato (.eq (senc x n) x)] }).map
    (·.length) == some 0
-- cycles
#guard (cyclicStep "a" { less := [("a", "b"), ("b", "a")] }).map (·.length) == some 0
#guard (cyclicStep "a" { less := [("a", "b")] }).isNone

-- A first certificate, checked end to end: in `Artificial`, every `Fin(x, k)` follows the
-- attacker's sending `x` (`K(x)`, the action of `ISend`, which provides `In(x)`).
--   lemma Fin_sent: "All x k #i. Fin(x, k) @ #i ==> Ex #j. K(x) @ #j & #j < #i"
-- The certificate opens the negation, solves `Fin(x, k) @ #i` with `Step2`, its premise
-- `In(x)` with `ISend` at `#vf`, instantiates `∀ #j` with `#vf`, and the instance
-- `¬(#vf < #i)` with the edge from `#vf` to `#i`, which leaves false.
def xT : TheoryTerm := .var ⟨"x", .msg⟩
def finSent : Tamarin.Semantics.Lemma where
  name := "Fin_sent"
  traceQuantifier := .allTraces
  formula :=
    .all (.msg ⟨"x", .msg⟩) (.all (.msg ⟨"k", .msg⟩) (.all (.time "i")
      (.imp (.action ⟨"Fin", false, [xT, kT]⟩ "i")
        (.ex (.time "j") (.and (.action ⟨"K", false, [xT]⟩ "j") (.tless "j" "i"))))))
def finSentNeg : GF :=
  .guarded .ex [.msg ⟨"x", .msg⟩, .msg ⟨"k", .msg⟩, .time "i"]
    [.action ⟨"Fin", false, [xT, kT]⟩ "i"]
    (.guarded .all [.time "j"] [.action ⟨"K", false, [xT]⟩ "j"] (gnotAtom (.less "j" "i")))
theorem finSent_conv : convert 100 true finSent.formula = some finSentNeg := by native_decide
def finSentCert : Cert :=
  .step (.ex finSentNeg [.msg ⟨"x", .msg⟩, .msg ⟨"k", .msg⟩, .time "i"])
  [.step (.action ⟨"Fin", false, [xT, kT]⟩ "i"
      [{ rule := 1, idx := 0, ren := [(vMsg "x", vMsg "x.1"), (vMsg "k", vMsg "k.1")] }])
    [.step (.premise "i" 1 [{ rule := 7, idx := 0, node := "vf", ren := [(vMsg "x", vMsg "x.2")] }])
      [.step (.all (.guarded .all [.time "j"] [.action ⟨"K", false, [xT]⟩ "j"]
            (gnotAtom (.less "j" "i"))) [] [("j", "vf")])
        [.step (.all (gnotAtom (.less "vf" "i")) [] [])
          [.step (.disj gfalse) []]]]]]
theorem finSent_check :
    checkS synUnifier Artificial.deep [] [] finSentCert (.ofGFs [finSentNeg]) = true := by
  native_decide
theorem artificial_sc : SigCert Artificial.deep.sig := sigCert_of_ok (by native_decide)
-- a wrong certificate is rejected: `Fin` at a node of `Step1`
#guard !checkS synUnifier Artificial.deep [] []
  (.step (.ex finSentNeg [.msg ⟨"x", .msg⟩, .msg ⟨"k", .msg⟩, .time "i"])
    [.step (.action ⟨"Fin", false, [xT, kT]⟩ "i"
      [{ rule := 0, idx := 0, ren := [(vMsg "x", vMsg "x.1"), (vMsg "k", vMsg "k.1")] }]) []])
  (.ofGFs [finSentNeg])

/-- `Fin_sent` holds in the book's semantics of `Artificial`, under the hypotheses of the
    certificate theorem. -/
theorem finSent_holds {FN PN : Type} [Tamarin.Semantics.PubConst PN] [DecidableEq FN] [DecidableEq PN]
    (hNF : NormalFormHyp FN PN Artificial.deep Artificial.deep.rules (.not finSent.formula))
    (hconf : Tamarin.Confluent FN PN Artificial.deep.sig.equations) (hci : ConstInj PN) :
    Tamarin.Semantics.Holds FN PN Artificial.deep finSent :=
  holds_of_certS (sextra := []) (extra := []) rfl (hNF.toMod artificial_sc.noAxioms)
    (EqFacts.of_sigCert artificial_sc hconf) (synUnifier_sound artificial_sc.noAxioms hci)
    finSent_conv (fun _ h => nomatch h) (fun _ h => nomatch h) [] finSentCert finSent_check

-- The kernel and compiled checker must agree on freshness. The name alone
-- does not identify a variable when the sorts differ.
private def renameX := [(vMsg "x", vMsg "y")]
example : decide (RenOkIn [] [] []) = true := rfl
example : RenOkIn [⟨"y", .fresh⟩] [vMsg "x"] renameX := by decide +kernel
#guard decide (RenOkIn [⟨"y", .fresh⟩] [vMsg "x"] renameX)
#guard !decide (RenOkIn [vMsg "z", vMsg "y"] [vMsg "x"] renameX)
#guard !decide (RenOkIn [] [vMsg "x"] [])

-- `KD` premises and chains, by hand: one source of `KU(~n)` in `Artificial`. A `Coerce`
-- node `vk` needs `KD(~n)`; it is reached by a chain from `IRecv` at `vl`, whose `Out(t)`
-- comes from `Step1` (conclusion 1) or `Reveal_key` (conclusion 0). In the `Step1` case,
-- `Fr(x.1)` makes `x.1` fresh, the chain goes through `d_0_sdec` (rule 16), and ends with
-- a direct edge (`~n.1 ↦ ~n`).
def nF : TheoryTerm := .var ⟨"n", .fresh⟩
def vF (s : String) : Var := ⟨s, .fresh⟩
def coerceNode : Node := ⟨"vk", .coerce, [kdFact nF], [kuAct nF], [kuFact nF]⟩
def afterKD : Option (List System) :=
  kdPremiseStep (kdShape .std Artificial.deep) "vk" 0 "vl" (vMsg "t") { nodes := [coerceNode] }
#guard nodesOf afterKD == some [[("vl", [outFact (.var (vMsg "t"))], [kdFact (.var (vMsg "t"))]),
  ("vk", [kdFact nF], [kuFact nF])]]
#guard (afterKD.map (·.map (·.chains))) == some [[((tp "vl", 0), (tp "vk", 0))]]
def afterOut : Option (List System) :=
  premiseStep synUnifier Artificial.deep (dgRules .std Artificial.deep) "vl" 0
    [{ rule := 0, idx := 1, node := "j1", ren := [(vMsg "x", vMsg "x.1"), (vMsg "k", vMsg "k.1")] },
     { rule := 2, idx := 0, node := "j2", ren := [(vMsg "k", vMsg "k.2")] }]
    ((afterKD.getD []).headD {})
#guard (afterOut.map (·.length)) == some 2
def afterFr : Option (List System) :=
  premiseStep synUnifier Artificial.deep (dgRules .std Artificial.deep) "j1" 0 [{ rule := 3, idx := 0, node := "f1", ren := [(vF "x", vF "n.1")] }]
    ((afterOut.getD []).headD {})
def afterChain1 : Option (List System) :=
  chainStep synUnifier Artificial.deep (dgRules .std Artificial.deep) (NDSpec.std.noEdge Artificial.deep.sig) ("vl", 0) ("vk", 0) false
    [{ rule := 16, idx := 0, node := "vr", ren := [(vMsg "x.0", vMsg "a.0"), (vMsg "x.1", vMsg "a.1")] }]
    ((afterFr.getD []).headD {})
#guard (afterChain1.map (·.map (·.chains))) == some [[((tp "vr", 0), (tp "vk", 0))]]
#guard nodesOf (afterChain1.map (·.map (fun Γ => { Γ with nodes := Γ.nodes.take 1 }))) ==
  some [[("vr", [kdFact (senc (.var (vF "n.1")) (.var (vMsg "k.1"))), kuFact (.var (vMsg "k.1"))],
    [kdFact (.var (vF "n.1"))])]]
def afterChain2 : Option (List System) :=
  chainStep synUnifier Artificial.deep (dgRules .std Artificial.deep) (NDSpec.std.noEdge Artificial.deep.sig) ("vr", 0) ("vk", 0) true [] ((afterChain1.getD []).headD {})
#guard (afterChain2.map (·.map (fun Γ => (Γ.chains, Γ.edges.take 1)))) ==
  some [([], [((tp "vr", 0), (tp "vk", 0))])]
-- the direct case must be followed when it unifies, and an omitted destruction rule that
-- unifies is rejected
#guard (chainStep synUnifier Artificial.deep (dgRules .std Artificial.deep) (NDSpec.std.noEdge Artificial.deep.sig) ("vr", 0) ("vk", 0) false [] ((afterChain1.getD []).headD {})).isNone
#guard (chainStep synUnifier Artificial.deep (dgRules .std Artificial.deep) (NDSpec.std.noEdge Artificial.deep.sig) ("vl", 0) ("vk", 0) false [] ((afterFr.getD []).headD {})).isNone

-- merges: two `Fresh` nodes for `~n` are one (DG4); then their linear `Fr(~n)` feeds two
-- premises of one node, which no graph has (DG3)
def freshNode (i : String) : Node := ⟨i, .fresh, [], [], [⟨"Fr", false, [nF]⟩]⟩
def sysM : System :=
  { nodes := [freshNode "f1", freshNode "f2",
      ⟨"a", .proto "Step1", [⟨"Fr", false, [nF]⟩, ⟨"Fr", false, [.var (vF "m")]⟩], [], []⟩]
    edges := [(("f1", 0), ("a", 0)), (("f2", 0), ("a", 1))] }
def afterM : Option (List System) := mergeStep Artificial.deep (kuActsConcs .std Artificial.deep) .fresh "f1" "f2" sysM
#guard (afterM.map (·.map (·.edges))) == some [[((tp "f1", 0), (tp "a", 0)), ((tp "f1", 0), (tp "a", 1))]]
#guard ((nodeUnifyStep synUnifier "f1" ((afterM.getD []).headD {})).map (·.map (·.nodes.length))) ==
  some [2]
#guard ((clashLinStep (("f1", 0), ("a", 0)) (("f1", 0), ("a", 1)) ((afterM.getD []).headD {})).map
  (·.length)) == some 0
#guard (mergeStep Artificial.deep (kuActsConcs .std Artificial.deep) .fresh "f1" "a" sysM).isNone

-- normal-form contradictions and orderings
def kF : TheoryTerm := .var ⟨"k", .fresh⟩
def pA : TheoryTerm := .var ⟨"A", .pub⟩
def pairT (a b : TheoryTerm) : TheoryTerm := .app "pair" [a, b]
def kdNode (i : String) (t : TheoryTerm) : Node := ⟨i, .irecv, [outFact t], [], [kdFact t]⟩
-- `KD(<$A, 'c'>)` is forbidden; `KD(~n)` and `KD(<$A, x>)` are not
#guard (forbiddenKDStep Artificial.deep "a" (pairT pA (.pub "c"))
  { nodes := [kdNode "a" (pairT pA (.pub "c"))] }).map (·.length) == some 0
#guard (forbiddenKDStep Artificial.deep "a" nF { nodes := [kdNode "a" nF] }).isNone
#guard (forbiddenKDStep Artificial.deep "a" (pairT pA x) { nodes := [kdNode "a" (pairT pA x)] }).isNone
-- `KD(~n)` comes before `KU(~n)`
#guard (kdKuOrderStep Artificial.deep (kuActsConcs .std Artificial.deep) "a" "vk" nF
  { nodes := [kdNode "a" nF], formulas := [.ato (.action (kuAct nF) "vk")] }).map
    (·.map (·.less)) == some [[(tp "a", tp "vk")]]
-- a chain from `KD(senc(~n, ~k))` cannot end in a pair; from `KD(senc(x, ~k))` it might
def chainSys (ts te : TheoryTerm) : System :=
  { nodes := [kdNode "vl" ts, ⟨"b", .proto "B", [kdFact te], [], []⟩], chains := [(("vl", 0), ("b", 0))] }
#guard (impossibleChainStep [] (destrSub .std Artificial.deep) ("vl", 0) ("b", 0)
  (chainSys (senc nF kF) (pairT x y))).map (·.length) == some 0
#guard (impossibleChainStep [] (destrSub .std Artificial.deep) ("vl", 0) ("b", 0) (chainSys (senc nF kF) nF)).isNone
#guard (impossibleChainStep [] (destrSub .std Artificial.deep) ("vl", 0) ("b", 0) (chainSys (senc x kF) (pairT x y))).isNone

-- a term not in normal form modulo AC: `xo` is AC with unit `z`, so its rules are
-- `xo(x, z) → x` (0), `xo(x, x) → z` (1) and `xo(xo(x, y), x) → y` (2)
def sigXo : Tamarin.Semantics.Signature :=
  { funs := [⟨"xo", 2, false⟩, ⟨"z", 0, false⟩], ac := [⟨"xo", some "z", none⟩] }
def thXo : Theory := { sig := sigXo, rules := [], restrictions := [], lemmas := [] }
def xo (a b : TheoryTerm) : TheoryTerm := .app "xo" [a, b]
def mF : TheoryTerm := .var ⟨"m", .fresh⟩
def cF : TheoryTerm := .var ⟨"c", .fresh⟩
def eqX (k : Nat) : Var := ⟨s!"x.{k}", .msg⟩
def nonNormalSys (v : TheoryTerm) : System := { nodes := [⟨"a", .irecv, [outFact v], [], []⟩] }
-- `xo(~n, xo(~m, ~n))` is, modulo AC, the instance `xo(xo(~n, ~m), ~n)` of rule 2, which is
-- no syntactic subterm of it
#guard !Term.isSub (xo (xo nF mF) nF) (xo nF (xo mF nF))
#guard (nonNormalStep thXo "a" (xo (xo nF mF) nF) 2 [(eqX 0, nF), (eqX 1, mF)]
  (nonNormalSys (xo nF (xo mF nF)))).map (·.length) == some 0
-- `xo(~n, xo(~m, xo(~c, ~n)))` has the redex `xo(~n, ~n)` of rule 1 among its arguments under `xo`
#guard (nonNormalStep thXo "a" (xo nF nF) 1 [(eqX 0, nF)]
  (nonNormalSys (xo nF (xo mF (xo cF nF))))).map (·.length) == some 0
-- `xo(~n, xo(~m, ~c))` has no redex modulo AC
#guard (nonNormalStep thXo "a" (xo nF nF) 1 [(eqX 0, nF)] (nonNormalSys (xo nF (xo mF cF)))).isNone
#guard (nonNormalStep thXo "a" (xo (xo nF mF) nF) 2 [(eqX 0, nF), (eqX 1, mF)]
  (nonNormalSys (xo nF (xo mF cF)))).isNone
-- the term must be the rule's instance modulo AC: `xo(~n, ~m)` is no instance of rule 1
#guard (nonNormalStep thXo "a" (xo nF mF) 1 [(eqX 0, nF)] (nonNormalSys (xo nF (xo mF cF)))).isNone

-- the ordering of fresh values: `Step1` at `s` consumes `Fr(~n)`, so it comes before
-- `Reveal_key` at `b`, whose `Key(~n)` contains `~n`
#guard freshWF .std Artificial.deep
def sysFresh (jref : RuleRef) : System :=
  { nodes := [⟨"s", .proto "Step1", [frFact nF, frFact kF], [], []⟩,
              ⟨"b", jref, [⟨"Key", false, [nF]⟩], [], []⟩] }
#guard (freshOrderStep synUnifier (freshWF .std Artificial.deep) "s" "b" (vF "n") [] (sysFresh (.proto "Reveal_key"))).map
  (·.map (·.less)) == some [[(tp "s", tp "b")]]
-- not for a `Fresh` node, nor for a node that may be the consumer itself
#guard (freshOrderStep synUnifier (freshWF .std Artificial.deep) "s" "b" (vF "n") [] (sysFresh .fresh)).isNone
#guard (freshOrderStep synUnifier (freshWF .std Artificial.deep) "s" "b" (vF "n") []
  { nodes := [⟨"s", .proto "Step1", [frFact nF, frFact kF], [], []⟩,
              ⟨"b", .proto "Step1", [frFact nF, frFact (.var (vF "m"))], [], []⟩] }).isNone

-- renaming: `~n ↦ ~n.1`, `k ↦ x` with `x` unused, `#i ↦ #j` with `#j` unused; a swap is
-- fine; a collision with an unrenamed variable is not
def sysR : System :=
  { nodes := [⟨"i", .proto "Step1", [frFact nF], [], [⟨"Key", false, [kT]⟩]⟩],
    formulas := [.ato (.action ⟨"A", false, [nF, kT]⟩ "i")] }
#guard (renameStep [(vF "n", vF "n.1"), (vMsg "k", vMsg "x")] [("i", "j")] sysR).map
  (·.map (fun Γ => (Γ.nodes.map (·.id), Γ.formulas))) ==
  some [([tp "j"], [GF.ato (.action ⟨"A", false, [.var (vF "n.1"), xT]⟩ "j")])]
#guard (renameStep [(vMsg "k", vMsg "x"), (vMsg "x", vMsg "k")] [] sysR).isSome
#guard (renameStep [(vF "n", vF "m")] [] { sysR with formulas := [.ato (.action ⟨"A", false, [.var (vF "m")]⟩ "i")] }).isNone
#guard (renameStep [(vF "n", vMsg "n")] [] sysR).isNone
-- `¬(#i = #j)` splits into two orderings, which become constraints
#guard (neqSplitStep "i" "j" { formulas := [gnotAtom (.teq "i" "j")] }).map (·.map (·.formulas)) ==
  some [[.disj [.ato (.less "i" "j"), .ato (.less "j" "i")]]]
#guard (lessAtomStep "i" "j" { formulas := [.ato (.less "i" "j")] }).map (·.map (fun Γ => (Γ.formulas, Γ.less))) ==
  some [([], [(tp "i", tp "j")])]
-- `#i = #j` merges the two node variables
#guard (mergeStep Artificial.deep (kuActsConcs .std Artificial.deep) .teq "i" "j" { formulas := [.ato (.teq "i" "j")], less := [("j", "k")] }).map
  (·.map (·.less)) == some [[(tp "i", tp "k")]]

-- In revAll, i is free and j is bound. Merging i into j would capture it.
-- The outer quantifier in keysNeg binds i, so the same merge leaves it unchanged.
private def mergeToJ (g : GF) :=
  mergeStep Artificial.deep (kuActsConcs .std Artificial.deep) .teq "j" "i"
    { formulas := [.ato (.teq "j" "i"), g] }

#guard (mergeToJ revAll).isNone
#guard (mergeToJ keysNeg).isSome

-- Only a changed formula needs to exclude the binders in the image of x.
private def unifyX (t : TheoryTerm) (g : GF) :=
  unifyIn synUnifier (.ofGFs [g]) ⟨"A", false, [x]⟩ ⟨"A", false, [t]⟩

#guard (unifyX (senc kT n) (.conj [keysNeg, .ato (.eq x y)])).isNone
#guard (unifyX (senc kT n) keysNeg).isSome
#guard (unifyX x keysNeg).isSome

-- monotone positions of injective facts: a counter `Cnt(~id, c)` that `Up` replaces by
-- `Cnt(~id, h(c))`, and `Down`, which would undo it
def cntInit : Rule :=
  { name := "Init", premises := [frFact nF], actions := [], conclusions := [⟨"Cnt", false, [nF, .pub "zero"]⟩] }
def cntUp : Rule :=
  { name := "Up", premises := [⟨"Cnt", false, [nF, xT]⟩], actions := [],
    conclusions := [⟨"Cnt", false, [nF, .app "h" [xT]]⟩] }
def cntKeep : Rule :=
  { name := "Keep", premises := [⟨"Cnt", false, [nF, xT]⟩], actions := [],
    conclusions := [⟨"Cnt", false, [nF, xT]⟩] }
def cntDown : Rule :=
  { name := "Down", premises := [⟨"Cnt", false, [nF, .app "h" [xT]]⟩], actions := [],
    conclusions := [⟨"Cnt", false, [nF, xT]⟩] }
def sigCnt : Tamarin.Semantics.Signature :=
  Tamarin.Semantics.Signature.pairing.merge Tamarin.Semantics.Signature.hashing
def thCnt (rs : List Rule) : Theory := ⟨sigCnt, rs, [], []⟩
-- strictly increasing with `Init` and `Up`; with `Keep` increasing only; with `Down` neither;
-- never constant
#guard injMono (thCnt [cntInit, cntUp]) (dgRules .std (thCnt [cntInit, cntUp])) (frOnly .std (thCnt [cntInit, cntUp])) "Cnt" 2 1 true false
#guard !injMono (thCnt [cntInit, cntUp]) (dgRules .std (thCnt [cntInit, cntUp])) (frOnly .std (thCnt [cntInit, cntUp])) "Cnt" 2 1 true true
#guard !injConst (dgRules .std (thCnt [cntInit, cntUp])) (frOnly .std (thCnt [cntInit, cntUp])) "Cnt" 2 1
#guard !injMono (thCnt [cntInit, cntUp, cntKeep]) (dgRules .std (thCnt [cntInit, cntUp, cntKeep])) (frOnly .std (thCnt [cntInit, cntUp, cntKeep])) "Cnt" 2 1 true false &&
  injMono (thCnt [cntInit, cntUp, cntKeep]) (dgRules .std (thCnt [cntInit, cntUp, cntKeep])) (frOnly .std (thCnt [cntInit, cntUp, cntKeep])) "Cnt" 2 1 false false
#guard !injMono (thCnt [cntInit, cntUp, cntDown]) (dgRules .std (thCnt [cntInit, cntUp, cntDown])) (frOnly .std (thCnt [cntInit, cntUp, cntDown])) "Cnt" 2 1 false false &&
  !injMono (thCnt [cntInit, cntUp, cntDown]) (dgRules .std (thCnt [cntInit, cntUp, cntDown])) (frOnly .std (thCnt [cntInit, cntUp, cntDown])) "Cnt" 2 1 false true
#guard injMono (thCnt [cntInit, cntDown]) (dgRules .std (thCnt [cntInit, cntDown])) (frOnly .std (thCnt [cntInit, cntDown])) "Cnt" 2 1 true true
-- AC regrouping preserves strict growth. A reducible symbol still blocks the test.
#guard properSub sigCnt xT (.app "h" [.app "pair" [xT, nF]]) && !properSub sigCnt xT xT &&
  !properSub sigCnt xT (.app "fst" [xT]) &&
  properSub (sigCnt.merge Tamarin.Semantics.Signature.multisets) xT (.app "union" [xT, nF]) &&
  !properSub (sigCnt.merge Tamarin.Semantics.Signature.multisets) xT (.app "union" [.app "fst" [xT], nF])
-- two nodes that take the counter with one value are one node; with a value and its hash,
-- the first is before the second (not the other way round)
def sysCnt (s u : TheoryTerm) : System :=
  { nodes := [⟨"i", .proto "Up", [⟨"Cnt", false, [nF, s]⟩], [], []⟩,
              ⟨"j", .proto "Up", [⟨"Cnt", false, [nF, u]⟩], [], []⟩] }
#guard (injMonoStep (thCnt [cntInit, cntUp]) (dgRules .std (thCnt [cntInit, cntUp])) (frOnly .std (thCnt [cntInit, cntUp])) "i" 0 "j" 0 1 true false .eqNode (sysCnt xT xT)).map
  (·.map (·.formulas)) == some [[.ato (.teq "i" "j")]]
#guard (injMonoStep (thCnt [cntInit, cntUp]) (dgRules .std (thCnt [cntInit, cntUp])) (frOnly .std (thCnt [cntInit, cntUp])) "i" 0 "j" 0 1 true false .eqNode (sysCnt xT (.app "h" [xT]))).isNone
#guard (injMonoStep (thCnt [cntInit, cntUp, cntKeep]) (dgRules .std (thCnt [cntInit, cntUp, cntKeep])) (frOnly .std (thCnt [cntInit, cntUp, cntKeep])) "i" 0 "j" 0 1 false false .eqNode (sysCnt xT xT)).isNone
#guard (injMonoStep (thCnt [cntInit, cntUp, cntKeep]) (dgRules .std (thCnt [cntInit, cntUp, cntKeep])) (frOnly .std (thCnt [cntInit, cntUp, cntKeep])) "i" 0 "j" 0 1 false false .less (sysCnt xT (.app "h" [xT]))).map
  (·.map (·.less)) == some [[(tp "i", tp "j")]]
#guard (injMonoStep (thCnt [cntInit, cntUp]) (dgRules .std (thCnt [cntInit, cntUp])) (frOnly .std (thCnt [cntInit, cntUp])) "j" 0 "i" 0 1 true false .less (sysCnt xT (.app "h" [xT]))).isNone
#guard (injMonoStep (thCnt [cntInit, cntDown]) (dgRules .std (thCnt [cntInit, cntDown])) (frOnly .std (thCnt [cntInit, cntDown])) "j" 0 "i" 0 1 true true .less (sysCnt xT (.app "h" [xT]))).isSome
-- `greater`: with `¬(s = u)` in the system and `u` a proper subterm of `s`, the same term or
-- a name, the second node is before the first; without the formula, or with `u` above `s`,
-- no step; for a decreasing position `s` and `u` exchanged
def sysCntNe (s u : TheoryTerm) : System :=
  { sysCnt s u with formulas := [gnotAtom (.eq s u)] }
#guard (injMonoStep (thCnt [cntInit, cntUp]) (dgRules .std (thCnt [cntInit, cntUp])) (frOnly .std (thCnt [cntInit, cntUp])) "i" 0 "j" 0 1 true false .greater
  (sysCntNe (.app "h" [xT]) xT)).map (·.map (·.less)) == some [[(tp "j", tp "i")]]
#guard (injMonoStep (thCnt [cntInit, cntUp]) (dgRules .std (thCnt [cntInit, cntUp])) (frOnly .std (thCnt [cntInit, cntUp])) "i" 0 "j" 0 1 true false .greater
  (sysCnt (.app "h" [xT]) xT)).isNone
#guard (injMonoStep (thCnt [cntInit, cntUp]) (dgRules .std (thCnt [cntInit, cntUp])) (frOnly .std (thCnt [cntInit, cntUp])) "i" 0 "j" 0 1 true false .greater
  (sysCntNe xT (.app "h" [xT]))).isNone
#guard (injMonoStep (thCnt [cntInit, cntUp]) (dgRules .std (thCnt [cntInit, cntUp])) (frOnly .std (thCnt [cntInit, cntUp])) "i" 0 "j" 0 1 true false .greater
  (sysCntNe xT (.pub "c"))).isSome
#guard (injMonoStep (thCnt [cntInit, cntUp]) (dgRules .std (thCnt [cntInit, cntUp])) (frOnly .std (thCnt [cntInit, cntUp])) "i" 0 "j" 0 1 true false .greater
  (sysCntNe xT (.var ⟨"n", .fresh⟩))).isSome
#guard (injMonoStep (thCnt [cntInit, cntUp]) (dgRules .std (thCnt [cntInit, cntUp])) (frOnly .std (thCnt [cntInit, cntUp])) "i" 0 "j" 0 1 true false .greater
  (sysCntNe xT (.var ⟨"y", .msg⟩))).isNone
#guard (injMonoStep (thCnt [cntInit, cntDown]) (dgRules .std (thCnt [cntInit, cntDown])) (frOnly .std (thCnt [cntInit, cntDown])) "i" 0 "j" 0 1 true true .greater
  (sysCntNe xT (.app "h" [xT]))).map (·.map (·.less)) == some [[(tp "j", tp "i")]]
#guard (injMonoStep (thCnt [cntInit, cntDown]) (dgRules .std (thCnt [cntInit, cntDown])) (frOnly .std (thCnt [cntInit, cntDown])) "i" 0 "j" 0 1 true true .greater
  (sysCntNe (.app "h" [xT]) xT)).isNone
-- the inequality in the other orientation, `¬(u = s)`
#guard (injMonoStep (thCnt [cntInit, cntUp]) (dgRules .std (thCnt [cntInit, cntUp])) (frOnly .std (thCnt [cntInit, cntUp])) "i" 0 "j" 0 1 true false .greater
  { sysCnt (.app "h" [xT]) xT with formulas := [gnotAtom (.eq xT (.app "h" [xT]))] }).map (·.map (·.less)) ==
  some [[(tp "j", tp "i")]]
-- a different first term: no step
#guard (injMonoStep (thCnt [cntInit, cntUp]) (dgRules .std (thCnt [cntInit, cntUp])) (frOnly .std (thCnt [cntInit, cntUp])) "i" 0 "j" 0 1 true false .eqNode
  { nodes := [⟨"i", .proto "Up", [⟨"Cnt", false, [nF, xT]⟩], [], []⟩,
              ⟨"j", .proto "Up", [⟨"Cnt", false, [.var (vF "m"), xT]⟩], [], []⟩] }).isNone
-- `injNeq`: two ordered nodes (either way) that take the counter at a strictly monotone
-- position have different terms there; not for unordered nodes, a position that is only
-- monotone, a position that is not monotone, the wrong direction or a different first term
def thUp : Theory := thCnt [cntInit, cntUp]
def sysCntLt (s u : TheoryTerm) (l : List (TimepointVar × TimepointVar)) : System :=
  { sysCnt s u with less := l }
def yT : TheoryTerm := .var ⟨"y", .msg⟩
#guard (injNeqStep thUp (dgRules .std thUp) (frOnly .std thUp) "i" 0 "j" 0 1 false
  (sysCntLt xT yT [(tp "i", tp "j")])).map (·.map (·.formulas)) == some [[gnotAtom (.eq xT yT)]]
#guard (injNeqStep thUp (dgRules .std thUp) (frOnly .std thUp) "i" 0 "j" 0 1 false
  (sysCntLt xT yT [(tp "j", tp "i")])).map (·.map (·.formulas)) == some [[gnotAtom (.eq xT yT)]]
#guard (injNeqStep thUp (dgRules .std thUp) (frOnly .std thUp) "i" 0 "j" 0 1 false
  (sysCntLt xT yT [])).isNone
#guard (injNeqStep thUp (dgRules .std thUp) (frOnly .std thUp) "i" 0 "j" 0 1 true
  (sysCntLt xT yT [(tp "i", tp "j")])).isNone
#guard (injNeqStep (thCnt [cntInit, cntUp, cntKeep]) (dgRules .std (thCnt [cntInit, cntUp, cntKeep]))
  (frOnly .std (thCnt [cntInit, cntUp, cntKeep])) "i" 0 "j" 0 1 false (sysCntLt xT yT [(tp "i", tp "j")])).isNone
#guard (injNeqStep (thCnt [cntInit, cntUp, cntDown]) (dgRules .std (thCnt [cntInit, cntUp, cntDown]))
  (frOnly .std (thCnt [cntInit, cntUp, cntDown])) "i" 0 "j" 0 1 false (sysCntLt xT yT [(tp "i", tp "j")])).isNone
#guard (injNeqStep (thCnt [cntInit, cntDown]) (dgRules .std (thCnt [cntInit, cntDown]))
  (frOnly .std (thCnt [cntInit, cntDown])) "i" 0 "j" 0 1 true (sysCntLt xT yT [(tp "i", tp "j")])).isSome
#guard (injNeqStep thUp (dgRules .std thUp) (frOnly .std thUp) "i" 0 "j" 0 0 false
  (sysCntLt xT yT [(tp "i", tp "j")])).isNone
#guard (injNeqStep thUp (dgRules .std thUp) (frOnly .std thUp) "i" 0 "j" 0 1 false
  { nodes := [⟨"i", .proto "Up", [⟨"Cnt", false, [nF, xT]⟩], [], []⟩,
              ⟨"j", .proto "Up", [⟨"Cnt", false, [.var (vF "m"), yT]⟩], [], []⟩],
    less := [(tp "i", tp "j")] }).isNone
-- `normalTerm`: a term with a reducible symbol has normal values when it is an argument of a
-- fact of a node (here an action), not otherwise; a term without reducible symbols always
#guard normalTerm thUp { nodes := [⟨"i", .proto "Up", [], [⟨"A", false, [.app "fst" [xT]]⟩], []⟩] }
  (.app "fst" [xT])
#guard !normalTerm thUp { nodes := [⟨"i", .proto "Up", [], [⟨"A", false, [.app "fst" [yT]]⟩], []⟩] }
  (.app "fst" [xT])
#guard normalTerm thUp {} (.app "h" [xT])

/-! ### Factoring with a refined sort (`factorAlt`)

The alternative binds `a` to its local `l : msg`; the factoring gives `a` the new variable `w`
with `μ w = l`. `l` fails `sortOk` for every sort but msg. For a fresh or public `w` it is
accepted when the alternative equates `l` with a system variable of that sort. -/

def fA : Var := ⟨"a", .msg⟩
def fL : TheoryTerm := .var ⟨"l", .msg⟩
def fFact (w : Var) (μw : TheoryTerm) (A : Alt) : Option Alt :=
  factorAlt sigArtificial [(fA, .var w)] [] [w] A [(w, μw)]

-- accepted: a fresh (a public) `w`, with a system variable of its sort equal to `l`
#guard (fFact ⟨"w", .fresh⟩ fL [(.var fA, fL), (.var ⟨"s", .fresh⟩, fL)]).isSome
#guard (fFact ⟨"w", .pub⟩ fL [(.var fA, fL), (.var ⟨"s", .pub⟩, fL)]).isSome
-- rejected: that variable is a local of the alternative
#guard (fFact ⟨"w", .fresh⟩ fL
  [(.var fA, fL), (.var ⟨"s", .fresh⟩, fL), (.var ⟨"b", .msg⟩, .var ⟨"s", .fresh⟩)]).isNone
-- rejected: it has another sort
#guard (fFact ⟨"w", .fresh⟩ fL [(.var fA, fL), (.var ⟨"s", .pub⟩, fL)]).isNone
-- rejected: the alternative does not have the pair
#guard (fFact ⟨"w", .fresh⟩ fL [(.var fA, fL)]).isNone
-- rejected: a msg-sorted `w` whose value fails `sortOk` (an undeclared symbol), even equated
-- with a system variable of sort msg
#guard (fFact ⟨"w", .msg⟩ (.app "undeclared" [fL])
  [(.var fA, .app "undeclared" [fL]), (.var ⟨"s", .msg⟩, .app "undeclared" [fL])]).isNone
-- rejected: a nat-sorted `w`, equated with a system variable of sort nat
#guard (fFact ⟨"w", .nat⟩ fL [(.var fA, fL), (.var ⟨"s", .nat⟩, fL)]).isNone

/-! ## Induction (`Cert/Induction.lean`): `Minimal_Loop_Example`, lemma `Start_before_Loop`

  Compared with Tamarin's induction cases as the exporter writes them
  (`tamarin-rs-cert/target/induction-build/out/loops/plain/
  Minimal_Loop_Example.Start_before_Loop.json`, the root `induction` events `f`, `neg`, `ih`),
  transcribed by hand from de Bruijn indices to names: the builder's formula decoder has no
  `last` atom. `last(#t)` is `#t = ℓ` and `¬last(#t)` is `¬(ℓ = #t)`. -/

def lX : TheoryTerm := .var ⟨"x", .msg⟩
def lℓ : TimepointVar := ⟨"ℓ"⟩
-- "∀ x #j. Loop(x) @ #j ⇒ (∃ #i. Start(x) @ #i ∧ #i < #j)"
def startBeforeLoop : Formula :=
  .all (.msg ⟨"x", .msg⟩) (.all (.time "j")
    (.imp (.action ⟨"Loop", false, [lX]⟩ "j")
      (.ex (.time "i") (.and (.action ⟨"Start", false, [lX]⟩ "i") (.tless "i" "j")))))
-- `neg`: "∃ x #j. Loop(x) @ #j ∧ ∀ #i. Start(x) @ #i ⇒ ¬(#i < #j)"
def loopNeg : GF :=
  .guarded .ex [.msg ⟨"x", .msg⟩, .time "j"] [.action ⟨"Loop", false, [lX]⟩ "j"]
    (.guarded .all [.time "i"] [.action ⟨"Start", false, [lX]⟩ "i"] (gnotAtom (.less "i" "j")))
-- `ih`: "∀ x #j. Loop(x) @ #j ⇒ last(#j) ∨ (∃ #i. Start(x) @ #i ∧ ¬last(#i) ∧ #i < #j)"
def loopIH : GF :=
  .guarded .all [.msg ⟨"x", .msg⟩, .time "j"] [.action ⟨"Loop", false, [lX]⟩ "j"]
    (.disj [.ato (.teq "j" lℓ),
      .guarded .ex [.time "i"] [.action ⟨"Start", false, [lX]⟩ "i"]
        (.conj [gnotAtom (.teq lℓ "i"), .ato (.less "i" "j")])])

#guard convert 100 true startBeforeLoop == some loopNeg
-- Tamarin's `gf2` (no restrictions): the negated lemma
#guard gconj [loopNeg] == loopNeg
-- base case: `f` of `empty_trace` is `gtf false`, the empty disjunction
#guard emptySat (gconj [loopNeg]) == some false
#guard gtf false == .disj []
-- step case: `ih`, and `f` of `non_empty_trace` is `gconj [neg, ih]`
#guard toIH lℓ (gconj [loopNeg]) == loopIH
#guard gconj [gconj [loopNeg], toIH lℓ (gconj [loopNeg])] == .conj [loopNeg, loopIH]
#guard (stepSystem (gconj [loopNeg]) lℓ []).formulas == [.conj [loopNeg, loopIH]]
-- the conditions of `checkSI` on `gf2`
#guard loopNeg.closedT && loopNeg.pinned && loopNeg.notBinds lℓ && !loopNeg.safety
#guard !loopNeg.notBinds "j"
-- `emptySat`: unknown for an atom outside every block and for an equality-only guard;
-- a universal block with an action guard is true
#guard emptySat (.ato (.less "i" "j")) == none
#guard emptySat (.guarded .all [.time "i"] [.teq "i" "i"] gfalse) == none
#guard emptySat (.conj [loopIH, .guarded .all [.time "i"] [.action ⟨"A", false, []⟩ "i"] gfalse]) ==
  some true
#guard emptySat (.disj [loopNeg, loopIH]) == some true

-- pinning: every timepoint variable of a universal block is tied to one of its action guards
-- or to a variable that the block does not bind, through its guards `#i = #j`
def actA (i : TimepointVar) : GAtom := .action ⟨"A", false, []⟩ i
-- accepted: an action guard
#guard (GF.guarded .all [.time "i"] [actA "i"] gfalse).pinned
-- accepted: tied to an action guard through `#j = #i`, in either order and in a chain
#guard (GF.guarded .all [.time "i", .time "j"] [actA "i", .teq "j" "i"] gfalse).pinned
#guard (GF.guarded .all [.time "i", .time "j", .time "k"]
  [.teq "k" "j", .teq "i" "j", actA "i"] gfalse).pinned
-- accepted: tied to the variable `#k` of an outer block
#guard (GF.guarded .ex [.time "k"] [actA "k"]
  (.guarded .all [.time "j"] [.teq "j" "k"] gfalse)).pinned
-- accepted: an existential block needs no pinning
#guard (GF.guarded .ex [.time "j"] [.eq lX lX] gfalse).pinned
-- rejected: no guard ties `#j`
#guard !(GF.guarded .all [.time "i", .time "j"] [actA "i"] gfalse).pinned
-- rejected: `#j` tied only to itself, or to another unpinned variable of the block
#guard !(GF.guarded .all [.time "j"] [.teq "j" "j"] gfalse).pinned
#guard !(GF.guarded .all [.time "j", .time "k"] [.teq "j" "k", .eq lX lX] gfalse).pinned
-- rejected: an unpinned block below a pinned one
#guard !(GF.guarded .ex [.time "k"] [actA "k"]
  (.guarded .all [.time "i", .time "j"] [actA "i", .less "j" "i"] gfalse)).pinned
-- safety: no existential block
#guard (GF.guarded .all [.time "i"] [actA "i"] (.ato (.less "i" "i"))).safety
#guard !(GF.conj [gtrue, .guarded .ex [.time "i"] [actA "i"] gtrue]).safety

/-! ## The step case's steps (`Cert/LastSteps.lean`): what the last node decides -/

def lApply (s : LStep) (Γ : System) : Option (List System) :=
  LStep.applyU synUnifier Artificial.deep (Tabs.of .std Artificial.deep) [] s Γ
def lAct (i : TimepointVar) : GF := .ato (actA i)
-- the formula evaluated: a disjunction with the atom (not an atom of the system itself)
def lOr (a : GAtom) : GF := .disj [.ato a, lAct "z"]
-- `ℓ < #j` (R4 `lastBefore`), with `#j` in the trace by an action atom
def lLess : GF := lOr (.less lℓ "j")
def lSys (tps : List TimepointVar) (fs : List GF) (less : List (TimepointVar × TimepointVar) := [])
    (nodes : List Node := []) : System :=
  { nodes := nodes, formulas := fs, less := less, iface := { tps := tps } }
-- accepted: `ℓ` is the interface's last variable and `#j` is in the trace
#guard (lApply (.evalL lLess [(.less lℓ "j", false)]) (lSys [lℓ] [lLess, lAct "j"])).map
  (·.map (·.formulas.length)) == some [2]
-- accepted: `#j` in the trace as a node
#guard (lApply (.evalL lLess [(.less lℓ "j", false)]) (lSys [lℓ] [lLess] [] [freshNode "j"])).isSome
-- rejected: `#j` is not known to be in the trace
#guard (lApply (.evalL lLess [(.less lℓ "j", false)]) (lSys [lℓ] [lLess])).isNone
-- rejected: `ℓ` is not the interface's last variable
#guard (lApply (.evalL lLess [(.less lℓ "j", false)]) (lSys [] [lLess, lAct "j"])).isNone
#guard (lApply (.evalL lLess [(.less lℓ "j", false)]) (lSys ["j"] [lLess, lAct "j"])).isNone
-- rejected: the ordering the other way, `#j < ℓ`, is not false
#guard (lApply (.evalL (lOr (.less "j" lℓ)) [(.less "j" lℓ, false)])
  (lSys [lℓ] [lOr (.less "j" lℓ), lAct "j"])).isNone
-- rejected: nor is `ℓ < #j` true
#guard (lApply (.evalL lLess [(.less lℓ "j", true)]) (lSys [lℓ] [lLess, lAct "j"])).isNone
-- `last(#i)`, the checker's `#i = ℓ` (R5 `after`): false if a node of the trace is after `#i`
def lLast : GF := lOr (.teq "i" lℓ)
#guard (lApply (.evalL lLast [(.teq "i" lℓ, false)]) (lSys [lℓ] [lLast, lAct "k"] [("i", "k")])).isSome
-- accepted: in the guard's orientation `ℓ = #i`
#guard (lApply (.evalL (lOr (.teq lℓ "i")) [(.teq lℓ "i", false)])
  (lSys [lℓ] [lOr (.teq lℓ "i"), lAct "k"] [("i", "k")])).isSome
-- rejected: `#k` is not known to be in the trace
#guard (lApply (.evalL lLast [(.teq "i" lℓ, false)]) (lSys [lℓ] [lLast] [("i", "k")])).isNone
-- rejected: `#k` is before `#i`, not after
#guard (lApply (.evalL lLast [(.teq "i" lℓ, false)]) (lSys [lℓ] [lLast, lAct "k"] [("k", "i")])).isNone
-- rejected: `ℓ` is not the interface's last variable
#guard (lApply (.evalL lLast [(.teq "i" lℓ, false)]) (lSys ["m"] [lLast, lAct "k"] [("i", "k")])).isNone
-- `#i < #l` with `#l` the last node (R4 `lastNonUnifiable`): true for nodes of different rules
def lNon : GF := lOr (.less "i" "l")
def lNodes : List Node := [freshNode "i", kdNode "l" nF]
#guard (lApply (.evalL lNon [(.less "i" "l", true)]) (lSys ["l"] [lNon] [] lNodes)).isSome
-- rejected: the ordering the other way
#guard (lApply (.evalL (lOr (.less "l" "i")) [(.less "l" "i", true)])
  (lSys ["l"] [lOr (.less "l" "i")] [] lNodes)).isNone
-- rejected: `#l` is not the interface's last variable
#guard (lApply (.evalL lNon [(.less "i" "l", true)]) (lSys ["i"] [lNon] [] lNodes)).isNone
-- rejected: nodes of one rule may be one node
#guard (lApply (.evalL lNon [(.less "i" "l", true)])
  (lSys ["l"] [lNon] [] [freshNode "i", freshNode "l"])).isNone
-- `last(ℓ)` (R5 `isLast`)
#guard (lApply (.evalL (lOr (.teq lℓ lℓ)) [(.teq lℓ lℓ, true)]) (lSys [lℓ] [lOr (.teq lℓ lℓ)])).isSome

/-! `afterLast` (R3, `NodeAfterLast`): a node of the trace after the last node closes the branch -/
#guard (lApply (.afterLast "j") (lSys [lℓ] [lAct "j"] [(lℓ, "j")])).map List.length == some 0
-- accepted: along a path, `#j` a node
#guard (lApply (.afterLast "j") (lSys [lℓ] [] [(lℓ, "k"), ("k", "j")] [freshNode "j"])).map List.length ==
  some 0
-- rejected: `#j` is not known to be in the trace
#guard (lApply (.afterLast "j") (lSys [lℓ] [] [(lℓ, "j")])).isNone
-- rejected: `#j` is before the last node
#guard (lApply (.afterLast "j") (lSys [lℓ] [lAct "j"] [("j", lℓ)])).isNone
-- rejected: the variable `ℓ` is not the interface's last variable
#guard (lApply (.afterLast "j") (lSys [] [lAct "j"] [(lℓ, "j")])).isNone

/-! `injLast` (R6, `mergeLastInjectiveFactNodes`): the edge from `#i` into the last node `#k`
  carries the injective `Cnt(~n, …)`, and `#j`, after `#i`, has `Cnt(~n, …)`: `#j = #k` -/
def thC : Theory := thCnt [cntInit, cntUp]
def cntF (t : TheoryTerm) : Tamarin.Semantics.Fact TheoryTerm := ⟨"Cnt", false, [nF, t]⟩
def upNode (i : String) (t : TheoryTerm) : Node := ⟨i, .proto "Up", [cntF t], [], [cntF (.app "h" [t])]⟩
def ilSys (tps : List TimepointVar) (less : List (TimepointVar × TimepointVar)) (jn : Node) : System :=
  { nodes := [upNode "i" xT, upNode "k" (.app "h" [xT]), jn],
    edges := [(("i", 0), ("k", 0))], less := less, iface := { tps := tps } }
def ilApply (j : TimepointVar) (Γ : System) : Option (List System) :=
  injLastStep (dgRules .std thC) (frOnly .std thC) (("i", 0), ("k", 0)) j true 0 Γ
#guard injTag (dgRules .std thC) (frOnly .std thC) "Cnt" 2
-- accepted: `#k` is the last node and `#j` is after `#i`
#guard (ilApply "j" (ilSys ["k"] [("i", "j")] (upNode "j" (.var (vMsg "y"))))).map
  (·.map (·.formulas)) == some [[.ato (.teq "j" "k")]]
-- rejected: `#k` is not the interface's last variable
#guard (ilApply "j" (ilSys [] [("i", "j")] (upNode "j" (.var (vMsg "y"))))).isNone
#guard (ilApply "j" (ilSys ["j"] [("i", "j")] (upNode "j" (.var (vMsg "y"))))).isNone
-- rejected: `#j` is not after `#i` (the other way)
#guard (ilApply "j" (ilSys ["k"] [("j", "i")] (upNode "j" (.var (vMsg "y"))))).isNone
-- rejected: `#j`'s fact has another first term
#guard (ilApply "j" (ilSys ["k"] [("i", "j")]
  ⟨"j", .proto "Up", [⟨"Cnt", false, [.var (vF "m"), xT]⟩], [], []⟩)).isNone

-- Tamarin's split of the restrictions (`formulaToSystem`): the closed safety formulas, and the
-- others (an existential block, or a free timepoint variable), conjoined to the inducted formula
def rSafe : GF := .guarded .all [.time "i"] [actA "i"] gfalse
def rEx : GF := .guarded .ex [.time "i"] [actA "i"] gtrue
def rOpen : GF := .guarded .all [] [actA "i"] gfalse
#guard splitRestrictions [rSafe, rEx, rOpen] == ([rSafe], [rEx, rOpen])
#guard rEx.closedT && rEx.closedM && !rOpen.closedT
#guard !(GF.guarded .all [] [.action ⟨"A", false, [xT]⟩ "i"] gfalse).closedM

/-! ### Chains through a multiset union (`unionChainStep`) -/

def sigU : Tamarin.Semantics.Signature :=
  (Tamarin.Semantics.Signature.pairing.merge Tamarin.Semantics.Signature.hashing).merge
    Tamarin.Semantics.Signature.multisets
def thU : Theory := ⟨sigU, [], [], []⟩
def zU : TheoryTerm := .var ⟨"z", .msg⟩
def cU : TheoryTerm := .pub "c"
def hnU : TheoryTerm := .app "h" [n]
def unU (a b : TheoryTerm) : TheoryTerm := .app "union" [a, b]
/-- The chain from `vr : Out(s) --> KD(s)` to the premise of `vk : KD(x) --[KU(x)]-> KU(x)`,
    with the node `vu : KD(z) --[KU(z)]-> KU(z)` before `vr` (or after it, `late`). -/
def sysU (s : TheoryTerm) (late : Bool := false) : System :=
  { nodes := [⟨"vr", .irecv, [outFact s], [], [kdFact s]⟩,
              ⟨"vk", .coerce, [kdFact x], [kuAct x], [kuFact x]⟩,
              ⟨"vu", .coerce, [kdFact zU], [kuAct zU], [kuFact zU]⟩]
    chains := [(("vr", 0), ("vk", 0))]
    less := [if late then ("vr", "vu") else ("vu", "vr")] }
def uStep (s : TheoryTerm) (direct : Bool) (comps : List TheoryTerm)
    (known : List (Var × TimepointVar)) (late : Bool := false) (j : TimepointVar := "vj")
    (loose : List (Var × Var × Nat) := []) (Γ : System := sysU s late) : Option (List System) :=
  unionChainStep synUnifier thU (dgRules .std thU) (kuActsConcs .std thU) (ctorOnly sigU)
    ("vr", 0) ("vk", 0) direct j comps known loose Γ
/-- The conclusions of the cases' new nodes `vj` (none for the direct case). -/
def uConcs (r : Option (List System)) : Option (List (List (Tamarin.Semantics.Fact TheoryTerm))) :=
  r.map (·.map (fun Γ => (Γ.nodes.find? (·.id == tp "vj")).elim [] (·.conclusions)))

#guard "union" ∈ ctorOnly sigU && kuActsConcs .std thU
-- `KD('c' ++ h(~n))`: the direct case and one case per component, in the order of `comps`
#guard uConcs (uStep (unU cU hnU) true [cU, hnU] []) == some [[], [kdFact cU], [kdFact hnU]]
#guard uConcs (uStep (unU cU hnU) true [hnU, cU] []) == some [[], [kdFact hnU], [kdFact cU]]
-- each case: the node, the edge from the chain's start, the chain from the node on
#guard ((uStep (unU cU hnU) true [cU, hnU] []).map (·.drop 1 |>.map (fun Γ => (Γ.edges, Γ.chains)))) ==
  some [([((tp "vr", 0), (tp "vj", 0))], [((tp "vj", 0), (tp "vk", 0))]),
        ([((tp "vr", 0), (tp "vj", 0))], [((tp "vj", 0), (tp "vk", 0))])]
-- duplicates are kept (Tamarin's `'1' + '1' + NCC` has three cases)
#guard uConcs (uStep (unU cU (unU cU hnU)) true [cU, cU, hnU] []) ==
  some [[], [kdFact cU], [kdFact cU], [kdFact hnU]]
-- rejected: a wrong component list (missing, extra, or a union as a component)
#guard (uStep (unU cU hnU) true [cU] []).isNone
#guard (uStep (unU cU hnU) true [cU, hnU, cU] []).isNone
#guard (uStep (unU cU hnU) true [unU cU hnU] []).isNone
#guard (uStep (unU cU (unU cU hnU)) true [cU, unU cU hnU] []).isNone
-- rejected: a missing case (the direct case, which unifies, left out)
#guard (uStep (unU cU hnU) false [cU, hnU] []).isNone
-- rejected: a node variable of the system as the new node
#guard (uStep (unU cU hnU) true [cU, hnU] [] (j := "vu")).isNone
-- `KD(z ++ 'c')` with `KU(z)` at `vu` before the chain's start: accepted with the witness …
#guard uConcs (uStep (unU zU cU) true [zU, cU] [(⟨"z", .msg⟩, "vu")]) ==
  some [[], [kdFact zU], [kdFact cU]]
-- … rejected without it, with a witness of another variable, or at a node after the start
#guard (uStep (unU zU cU) true [zU, cU] []).isNone
#guard (uStep (unU zU cU) true [zU, cU] [(⟨"y", .msg⟩, "vu")]).isNone
#guard (uStep (unU zU cU) true [zU, cU] [(⟨"z", .msg⟩, "vk")]).isNone
#guard (uStep (unU zU cU) true [zU, cU] [(⟨"z", .msg⟩, "vu")] (late := true)).isNone
-- a fresh variable needs no witness: its values are no unions
#guard uConcs (uStep (unU n cU) true [n, cU] []) == some [[], [kdFact n], [kdFact cU]]
-- not a union: the step does not apply
#guard (uStep (senc cU hnU) true [senc cU hnU] []).isNone

/-! ### Loose components (`unionLooseCase`, `elemSplitStep`, `elemKdKuOrderStep`) -/

def vaV : Var := ⟨"va", .msg⟩
def vbV : Var := ⟨"vb", .msg⟩
def e1V : Var := ⟨"e1", .msg⟩
def e2V : Var := ⟨"e2", .msg⟩
def vaT : TheoryTerm := .var vaV
def vbT : TheoryTerm := .var vbV
def faT : TheoryTerm := .var ⟨"a", .fresh⟩
def fbT : TheoryTerm := .var ⟨"b", .fresh⟩
/-- The counterexample of the union note: `w : KD(va)`, `u : KD(vb)`, and the chain from
    `vr : KD(va ++ vb)`; no `KU` of `va` or `vb`, so no exact case of a variable component. -/
def sysCx : System :=
  { nodes := [⟨"vr", .irecv, [outFact (unU vaT vbT)], [], [kdFact (unU vaT vbT)]⟩,
              ⟨"vk", .coerce, [kdFact x], [kuAct x], [kuFact x]⟩,
              ⟨"w", .irecv, [outFact vaT], [], [kdFact vaT]⟩,
              ⟨"u", .irecv, [outFact vbT], [], [kdFact vbT]⟩,
              ⟨"vu", .coerce, [kdFact vbT], [kuAct vbT], [kuFact vbT]⟩]
    chains := [(("vr", 0), ("vk", 0))] }
def looseCx : List (Var × Var × Nat) := [(vaV, e1V, 7), (vbV, e2V, 8)]
def uCx := uStep (unU vaT vbT) true [vaT, vbT] [] (loose := looseCx) (Γ := sysCx)
-- the cases: the direct one, and one per component whose hop concludes the element `e`
#guard uConcs uCx == some [[], [kdFact (.var e1V)], [kdFact (.var e2V)]]
-- … with the membership `e ∈ z` as a disjunction
#guard (uCx.map (·.map (·.disjs))) ==
  some [[], [⟨7, elemAlts vaT e1V⟩], [⟨8, elemAlts vbT e2V⟩]]
-- without a loose entry the step fails (no earlier `KU`); a loose entry is checked
#guard (uStep (unU vaT vbT) true [vaT, vbT] [] (Γ := sysCx)).isNone
#guard (uStep (unU vaT vbT) true [vaT, vbT] [] (loose := [(vaV, e1V, 7)]) (Γ := sysCx)).isNone
#guard (uStep (unU vaT vbT) true [vaT, vbT] [] (Γ := sysCx)
  (loose := [(vaV, vbV, 7), (vbV, e2V, 8)])).isNone
#guard (uStep (unU vaT vbT) true [vaT, vbT] [] (Γ := sysCx)
  (loose := [(vaV, e1V, 7), (vbV, ⟨"e2", .fresh⟩, 8)])).isNone
#guard (uStep (unU vaT vbT) true [vaT, vbT] [] (Γ := { sysCx with disjs := [⟨7, []⟩] })
  (loose := looseCx)).isNone
-- N6 on the hop of `vb`: the node `vj` before the action `KU(vb)` at `vu`
def cxB : System := (uCx.getD [] )[2]?.getD {}
#guard (elemKdKuOrderStep thU (kuActsConcs .std thU) (ctorOnly sigU) "vj" 8 "vu" cxB).map
  (·.map (·.less)) == some [[(tp "vj", tp "vu")]]
-- not for the disjunction of another hop, nor without the action
#guard (elemKdKuOrderStep thU (kuActsConcs .std thU) (ctorOnly sigU) "vj" 7 "vu" cxB).isNone
#guard (elemKdKuOrderStep thU (kuActsConcs .std thU) (ctorOnly sigU) "vj" 8 "vk" cxB).isNone
-- m05: `va := ~a ++ ~b` after the loose case, then the split resolves `e1` per component
def cxA : System := (uCx.getD [])[1]?.getD {}
def cxA' : Option (List System) :=
  eqStep synUnifier thU vaT (unU faT fbT) { cxA with formulas := [.ato (.eq vaT (unU faT fbT))] }
#guard (cxA'.map (·.map (·.disjs))) == some [[⟨7, elemAltsT (unU faT fbT) (.var e1V)⟩]]
def cxSplit (comps : List TheoryTerm) : Option (List System) :=
  (cxA'.bind (·[0]?)).bind (elemSplitStep synUnifier thU (ctorOnly sigU) "vj" 7 comps)
#guard (cxSplit [faT, fbT]).map (·.map (fun Γ => ((Γ.nodes.find? (·.id == tp "vj")).map (·.conclusions),
  Γ.disjs))) == some [(some [kdFact faT], []), (some [kdFact fbT], [])]
-- the split needs the flattening of the union
#guard (cxSplit [faT]).isNone
#guard (cxSplit [unU faT fbT]).isNone
-- a variable component keeps a membership: `va := ~a ++ z`
def cxZ : Option (List System) :=
  (eqStep synUnifier thU vaT (unU faT zU) { cxA with formulas := [.ato (.eq vaT (unU faT zU))] }).bind
    (·[0]?) |>.bind (elemSplitStep synUnifier thU (ctorOnly sigU) "vj" 7 [zU, faT])
#guard cxZ.map (·.map (·.disjs)) == some [[⟨7, elemAltsT zU (.var e1V)⟩], []]

/-! ### Expanding an alternative into its unifiers (`disjExpandStep`) -/

def exAV : Var := ⟨"a", .msg⟩
def exBV : Var := ⟨"b", .fresh⟩
/-- An alternative whose equation is unsolved: `senc(x, n) = senc(a, b)`, locals `a`, `b`. -/
def exA : Alt := [(senc x n, senc (.var exAV) (.var exBV))]
def exB : Alt := [(x, .pub "c")]
def exSys : System := { disjs := [⟨5, [exB, exA]⟩] }
def exRen : List (Var × Var) := [(exAV, ⟨"a.1", .msg⟩), (exBV, ⟨"b.1", .fresh⟩)]
/-- A unifier that answers two substitutions, and one that cannot tell. -/
def twoU : Unifier := ⟨fun _ _ => some [[(⟨"x", .msg⟩, .pub "c")], [(⟨"x", .msg⟩, .pub "d")]]⟩
def noU : Unifier := ⟨fun _ _ => none⟩

-- one unifier: the alternative becomes the bindings of the left sides' variables, in its place
#guard (disjExpandStep synUnifier 5 1 exRen exSys).map (·.map (·.disjs)) ==
  some [[⟨5, [exB, [(x, .var ⟨"a.1", .msg⟩), (n, .var ⟨"b.1", .fresh⟩)]]⟩]]
-- no unifier: the alternative disappears (a fresh name is no public constant)
#guard (disjExpandStep synUnifier 5 0 [] { disjs := [⟨5, [[(n, .pub "c")], exA]⟩] }).map (·.map (·.disjs)) ==
  some [[⟨5, [exA]⟩]]
-- several unifiers: one alternative each, in the unifier's order
#guard (disjExpandStep twoU 5 1 exRen exSys).map (·.map (·.disjs)) ==
  some [[⟨5, [exB, [(x, .pub "c"), (n, n)], [(x, .pub "d"), (n, n)]]⟩]]
-- the unifier cannot tell: the step fails (it does not drop the alternative)
#guard (disjExpandStep noU 5 1 exRen exSys).isNone
-- names for the locals that are not fresh, or not all of them: the step fails
#guard (disjExpandStep synUnifier 5 1 [(exAV, ⟨"x", .msg⟩), (exBV, ⟨"b.1", .fresh⟩)] exSys).isNone
#guard (disjExpandStep synUnifier 5 1 [(exAV, ⟨"a.1", .msg⟩)] exSys).isNone
-- A name used elsewhere in the system is local to an expanded alternative.
-- Applying that alternative to the whole system still requires global freshness.
private def outside : Disj := ⟨6, [[(.var ⟨"a.1", .msg⟩, .pub "c")]]⟩
private def overlap : System := { disjs := [⟨5, [exA]⟩, outside] }
#guard (disjExpandStep synUnifier 5 0 exRen overlap).map (·.map (·.disjs)) ==
  some [[⟨5, [[(x, .var ⟨"a.1", .msg⟩), (n, .var ⟨"b.1", .fresh⟩)]]⟩, outside]]
#guard (unifyAlt synUnifier overlap ⟨5, [exA]⟩ exA exRen).isNone
-- no such disjunction or alternative
#guard (disjExpandStep synUnifier 6 1 exRen exSys).isNone
#guard (disjExpandStep synUnifier 5 2 exRen exSys).isNone

-- Repeated left variables are kept once, and both occurrences of the
-- right-side local must receive the same fresh name.
private def sharedAlt : Alt := [(x, .var exAV), (y, .var exAV), (x, .var exAV)]
private def sharedU : Unifier := ⟨fun keep eqs =>
  let a : TheoryTerm := .var ⟨"a.1", .msg⟩
  if keep.get == [⟨"x", .msg⟩, ⟨"y", .msg⟩] && eqs == [(x, a), (y, a), (x, a)] then
    some [[(⟨"x", .msg⟩, a), (⟨"y", .msg⟩, a)]]
  else none⟩
#guard (expandAlt sharedU sharedAlt (exRen.take 1)) ==
  some [[(x, .var ⟨"a.1", .msg⟩), (y, .var ⟨"a.1", .msg⟩)]]

-- Even eliminating the sole alternative leaves one system. Only the
-- subsequent split of its empty disjunction has no children.
private def impossibleAlt : System := { disjs := [⟨5, [[(n, .pub "c")]]⟩] }
#guard !checkS synUnifier Artificial.deep [] [] (.step (.disjExpand 5 0 []) []) impossibleAlt
#guard checkS synUnifier Artificial.deep [] []
  (.step (.disjExpand 5 0 []) [.step (.disjSplit 5 [] []) []]) impossibleAlt

end CertTests
