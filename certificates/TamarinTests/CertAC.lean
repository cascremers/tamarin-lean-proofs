/-
  A theory with the built-in `multiset`, certified end to end from Tamarin's proof with the
  certificate theorems of the fragment with C and AC symbols (`Cert/Algebra/Main.lean`). The
  module is built by name (`lake build TamarinTests.CertAC`).

  The theory below corresponds to the proof record `certs/CertAC.used_gen.json`.

      builtins: multiset, symmetric-encryption
      rule Gen: [ Fr(~k) ] --[ Gen(~k) ]-> [ !Key(~k) ]
      rule Use: [ !Key(k), In(c) ] --[ Used(k, c) ]-> [ Out(senc(c, k)) ]
      rule Dec: [ !Key(k), In(c) ] --[ Dec(c) ]-> [ Out(sdec(c, k)) ]
      rule Bag: [ In(x), In(y) ] --[ Bag(x + y) ]-> [ Out(x + y) ]
      lemma used_gen: "All k m #i. Used(k, m) @ i ==> Ex #j. Gen(k) @ j & #j < #i"

  `Bag` applies the AC symbol and `Dec` a reducible function symbol; the proof of `used_gen`
  unifies no term with the AC symbol. The certificate is built by the untrusted builder
  (`Cert/Builder.lean`), which names variables as syntactic unification does, and is checked
  with the hybrid unifier (`hybridUnifier`, `Cert/Algebra/Unify.lean`); with the library's
  unifier alone the same certificate is rejected (the `#guard` below).

  `used_gen_holds` is `holds_of_certS_ac_checked`: the variants of the rules are those of
  families of substitutions that `tamarin-algebra` checks (`checkVariants`; the families are
  written as terms by `eval_lit%` from the library's search, about which nothing is assumed),
  and the only hypothesis left is `ConstInj`. `used_gen_holds_computed` is
  `holds_of_certS_ac_computed`, with the variants that the library's search computes
  (`computeVariants`), by the library's statement about the search.
  `used_gen_holds_trivial` is `holds_of_certS_ac_trivial` for the theory without `Dec`, whose
  rules are their own variants (`trivialVariants`).

  How each Boolean hypothesis is evaluated: `rfl` for the trace quantifier and for `convert`
  (`g` is defined as its result); `decide` for `noKU` of the lemma and of the (no)
  restrictions; `decide +kernel` for `sigCertBOk`, the rules' `Rule.inFragment`, `pairingOk`,
  `groundRhsOk` and `trivialVariants`; `decide +kernel` also for `checkVariants`, in its form
  `checkVariantsK` (`checkVariantsK_eq`); `cbv` for `sigChecks` and `computeVariants` (the
  kernel checks its proof without further axioms); `native_decide` for the two checks of the certificate (`checkS`)
  only: they evaluate the builder, which parses the export.
-/
import TamarinTests.CertFixtures
import TamarinCert.Algebra.Main
import TamarinCert.Algebra.Literal

set_option autoImplicit false

namespace CertAC

open CertFixtures Tamarin.Semantics Tamarin.Cert Tamarin.Cert.Builder Tamarin.Cert.Algebra Tamarin.Cert.NormalForm

def sig : Signature :=
  (Signature.pairing.merge Signature.symmetricEncryption).merge Signature.multisets

private def kf : TheoryTerm := .var ⟨"k", .fresh⟩
private def k : TheoryTerm := .var ⟨"k", .msg⟩
private def c : TheoryTerm := .var ⟨"c", .msg⟩
private def x : TheoryTerm := .var ⟨"x", .msg⟩
private def y : TheoryTerm := .var ⟨"y", .msg⟩
private def m : TheoryTerm := .var ⟨"m", .msg⟩

def genRule : Rule :=
  { name := "Gen"
    premises := [⟨"Fr", false, [kf]⟩]
    actions := [⟨"Gen", false, [kf]⟩]
    conclusions := [⟨"Key", true, [kf]⟩] }

def useRule : Rule :=
  { name := "Use"
    premises := [⟨"Key", true, [k]⟩, ⟨"In", false, [c]⟩]
    actions := [⟨"Used", false, [k, c]⟩]
    conclusions := [⟨"Out", false, [.app "senc" [c, k]]⟩] }

def decRule : Rule :=
  { name := "Dec"
    premises := [⟨"Key", true, [k]⟩, ⟨"In", false, [c]⟩]
    actions := [⟨"Dec", false, [c]⟩]
    conclusions := [⟨"Out", false, [.app "sdec" [c, k]]⟩] }

def bagRule : Rule :=
  { name := "Bag"
    premises := [⟨"In", false, [x]⟩, ⟨"In", false, [y]⟩]
    actions := [⟨"Bag", false, [.app "union" [x, y]]⟩]
    conclusions := [⟨"Out", false, [.app "union" [x, y]]⟩] }

def usedGen : Lemma :=
  { name := "used_gen"
    traceQuantifier := .allTraces
    formula :=
      .all (.msg ⟨"k", .msg⟩) (.all (.msg ⟨"m", .msg⟩) (.all (.time ⟨"i"⟩)
        (.imp (.action ⟨"Used", false, [k, m]⟩ ⟨"i"⟩)
          (.ex (.time ⟨"j"⟩) (.and (.action ⟨"Gen", false, [k]⟩ ⟨"j"⟩) (.tless ⟨"j"⟩ ⟨"i"⟩)))))) }

def theory : Theory := ⟨sig, [genRule, useRule, decRule, bagRule], [], [usedGen]⟩

/-- The theory without the rule `Dec`: no rule uses a reducible function symbol. -/
def theory0 : Theory := ⟨sig, [genRule, useRule, bagRule], [], [usedGen]⟩

/-- The families of substitutions of the four rules, from the library's search. -/
def fams : List (List TamarinAlgebra.Api.Subst) := eval_lit% (variantFamilies theory 100).getD []

/-- The variants of the four rules, from the families that `tamarin-algebra` checks: the rules
    as written and `Dec` with `c` an encryption under `k`. -/
def V : List Rule := (checkVariants theory 100000 100 fams).getD []

/-- The variants of the four rules, computed by `tamarin-algebra`. -/
def VC : List Rule := (computeVariants theory 100000 100).getD []

/-- The certificate that the builder makes from Tamarin's export, over the variants. -/
def built : GF × List SrcCert × Cert :=
  certOf (buildFixture (theory.withRules V) usedGen (include_str "certs/CertAC.used_gen.json"))

/-- The certificate over the computed variants. -/
def builtC : GF × List SrcCert × Cert :=
  certOf (buildFixture (theory.withRules VC) usedGen (include_str "certs/CertAC.used_gen.json"))

/-- The certificate for the theory without `Dec` (the export does not mention that rule). -/
def built0 : GF × List SrcCert × Cert :=
  certOf (buildFixture theory0 usedGen (include_str "certs/CertAC.used_gen.json"))

/-- The guarded form of the negated lemma. -/
def g : GF := (convert 100 true usedGen.formula).getD gfalse

/-! ## The hypotheses, by evaluation -/

theorem sigOk : sigCertBOk sig = true := by decide +kernel
theorem rulesOk : theory.rules.all (Rule.inFragment theory.sig) = true := by decide +kernel
theorem rulesOk0 : theory0.rules.all (Rule.inFragment theory0.sig) = true := by decide +kernel
theorem resOk : theory.restrictions.all noKU = true := by decide
theorem lemmaOk : noKU usedGen.formula = true := by decide
theorem pairOk : pairingOk sig = true := by decide +kernel
theorem groundOk : groundRhsOk sig = true := by decide +kernel
theorem trivial0 : trivialVariants theory0 = true := by decide +kernel
theorem conv : convert 100 true usedGen.formula = some g := rfl

set_option maxRecDepth 100000 in
set_option cbv.maxSteps 5000000 in
set_option maxHeartbeats 4000000 in
theorem canonOk : sigChecks sig 100000 = true := by cbv

set_option maxRecDepth 100000 in
set_option cbv.maxSteps 5000000 in
set_option maxHeartbeats 4000000 in
theorem computed : (computeVariants theory 100000 100).isSome = true := by cbv

theorem VC_eq : computeVariants theory 100000 100 = some VC := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp computed
  simp [VC, hv]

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

/-- The certificate checks with the hybrid unifier, over the computed variants. -/
theorem checkedC :
    checkS (hybridUnifier theory.sig) (theory.withRules VC) [] builtC.2.1 builtC.2.2 (.ofGFs [g]) = true := by
  native_decide

/-- The certificate checks with the hybrid unifier, over the rules as written. -/
theorem checked0 : checkS (hybridUnifier theory0.sig) theory0 [] built0.2.1 built0.2.2 (.ofGFs [g]) = true := by
  native_decide

-- five variants: the four rules as written, and `Dec` with `c` an encryption under `k`
#guard V.map (·.name) == ["Gen", "Use", "Dec", "Dec", "Bag"]
-- the search computes the same rules
#guard reprStr V == reprStr VC
-- the library's unifier names the variables of its answers differently: the certificate,
-- built for syntactic unification, is rejected with it
#guard !checkS (libUnifier theory.sig) (theory.withRules V) [] built.2.1 built.2.2 (.ofGFs [g])
-- the hybrid unifier answers an equation with the AC symbol by the library's unifier
#guard ((hybridUnifier sig).run (Thunk.pure [⟨"x", .msg⟩, ⟨"y", .msg⟩, ⟨"c", .msg⟩, ⟨"k", .msg⟩])
  [(.app "union" [x, y], .app "union" [c, k])]).map (·.length) == some 7
-- and an equation without it syntactically
#guard (hybridUnifier sig).run (Thunk.pure [⟨"x", .msg⟩, ⟨"y", .msg⟩, ⟨"c", .msg⟩])
  [(.app "senc" [x, y], .app "senc" [c, c])] == synUnifier.run (Thunk.pure []) [(.app "senc" [x, y], .app "senc" [c, c])]

/-! ## The theorems -/

/-- **`used_gen` holds in the semantics of the theory**, by Tamarin's proof: every hypothesis
    of `holds_of_certS_ac_checked` but `ConstInj` is an evaluation. -/
theorem used_gen_holds {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]
    (hci : ConstInj PN) : Holds FN PN theory usedGen :=
  holds_of_certS_ac_checked (sextra := []) (extra := []) rfl sigOk canonOk rulesOk resOk lemmaOk V_eq pairOk
    groundOk hci conv (fun _ h => by cases h) (fun _ h => by cases h) built.2.1 built.2.2
    checked

/-- `used_gen` by the computing path (`holds_of_certS_ac_computed`): the variants are those of
    the library's search. -/
theorem used_gen_holds_computed {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]
    (hci : ConstInj PN) : Holds FN PN theory usedGen :=
  holds_of_certS_ac_computed (sextra := []) (extra := []) rfl sigOk canonOk rulesOk resOk lemmaOk VC_eq pairOk
    groundOk hci conv (fun _ h => by cases h) (fun _ h => by cases h) builtC.2.1 builtC.2.2
    checkedC

/-- `used_gen` holds in the semantics of the theory without `Dec`, whose rules are their own
    variants (`holds_of_certS_ac_trivial`). -/
theorem used_gen_holds_trivial {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]
    (hci : ConstInj PN) : Holds FN PN theory0 usedGen :=
  holds_of_certS_ac_trivial (sextra := []) (extra := []) rfl sigOk canonOk rulesOk0 resOk lemmaOk trivial0 pairOk
    groundOk hci conv (fun _ h => by cases h) (fun _ h => by cases h) built0.2.1 built0.2.2
    checked0

/-! ## A proof through the rule with a reducible symbol

    `dec_gen` ("All c #i. Dec(c) @ i ==> Ex k #j. Gen(k) @ j & #j < #i") is proved through an
    instance of `Dec`, which has two variants: Tamarin's node has a variable for `sdec(c, k)`
    and a pending disjunction of the two substitutions (`eqDisj` in the export). The
    certificate's case for the node is a pattern with the two variants as members
    (`RuleCase.abs`) and that disjunction (`Cert/Disj.lean`). -/

def decGen : Lemma :=
  { name := "dec_gen"
    traceQuantifier := .allTraces
    formula :=
      .all (.msg ⟨"c", .msg⟩) (.all (.time ⟨"i"⟩)
        (.imp (.action ⟨"Dec", false, [c]⟩ ⟨"i"⟩)
          (.ex (.msg ⟨"k", .msg⟩) (.ex (.time ⟨"j"⟩)
            (.and (.action ⟨"Gen", false, [k]⟩ ⟨"j"⟩) (.tless ⟨"j"⟩ ⟨"i"⟩)))))) }

def builtDec : GF × List SrcCert × Cert :=
  certOf (buildFixture (theory.withRules V) decGen (include_str "certs/CertAC.dec_gen.json"))

def gDec : GF := (convert 100 true decGen.formula).getD gfalse

theorem lemmaOkDec : noKU decGen.formula = true := by decide
theorem convDec : convert 100 true decGen.formula = some gDec := rfl

theorem checkedDec :
    checkS (hybridUnifier theory.sig) (theory.withRules V) [] builtDec.2.1 builtDec.2.2 (.ofGFs [gDec]) = true := by
  native_decide

theorem dec_gen_holds {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]
    (hci : ConstInj PN) : Holds FN PN theory decGen :=
  holds_of_certS_ac_checked (sextra := []) (extra := []) rfl sigOk canonOk rulesOk resOk lemmaOkDec V_eq pairOk
    groundOk hci convDec (fun _ h => by cases h) (fun _ h => by cases h) builtDec.2.1 builtDec.2.2
    checkedDec

/-! ## A proof that forks on a unification modulo AC

    `open_init` ("All x y #i. Open(x, y) @ i ==> (Ex #j. Init(x, y) @ j) | (Ex #j. Init(y, x) @ j)")
    is proved by solving the premise `St(x + y)` of `Open` with the conclusion `St(~a + ~b)`
    of `Init`: the two facts have two unifiers modulo AC, and Tamarin's proof has a case for
    each. The checker's premise step gives two systems for the one rule case (its unifier is
    the library's), and the builder pairs each with the branch of Tamarin's that has the same
    system up to a renaming and modulo AC (`Builder.fork`). -/

private def af : TheoryTerm := .var ⟨"a", .fresh⟩
private def bf : TheoryTerm := .var ⟨"b", .fresh⟩

def initRule : Rule :=
  { name := "Init"
    premises := [⟨"Fr", false, [af]⟩, ⟨"Fr", false, [bf]⟩]
    actions := [⟨"Init", false, [af, bf]⟩]
    conclusions := [⟨"St", false, [.app "union" [af, bf]]⟩] }

def openRule : Rule :=
  { name := "Open"
    premises := [⟨"St", false, [.app "union" [x, y]]⟩]
    actions := [⟨"Open", false, [x, y]⟩]
    conclusions := [] }

def openInit : Lemma :=
  { name := "open_init"
    traceQuantifier := .allTraces
    formula :=
      .all (.msg ⟨"x", .msg⟩) (.all (.msg ⟨"y", .msg⟩) (.all (.time ⟨"i"⟩)
        (.imp (.action ⟨"Open", false, [x, y]⟩ ⟨"i"⟩)
          (.or (.ex (.time ⟨"j"⟩) (.action ⟨"Init", false, [x, y]⟩ ⟨"j"⟩))
            (.ex (.time ⟨"j"⟩) (.action ⟨"Init", false, [y, x]⟩ ⟨"j"⟩)))))) }

/-- The theory with the two rules. -/
def theoryF : Theory :=
  ⟨sig, [genRule, useRule, decRule, bagRule, initRule, openRule], [], [openInit]⟩

def famsF : List (List TamarinAlgebra.Api.Subst) := eval_lit% (variantFamilies theoryF 100).getD []

def VF : List Rule := (checkVariants theoryF 100000 100 famsF).getD []

def builtOpen : GF × List SrcCert × Cert :=
  certOf (buildFixture (theoryF.withRules VF) openInit (include_str "certs/CertAC.open_init.json"))

def gOpen : GF := (convert 100 true openInit.formula).getD gfalse

theorem rulesOkF : theoryF.rules.all (Rule.inFragment theoryF.sig) = true := by decide +kernel
theorem lemmaOkOpen : noKU openInit.formula = true := by decide
theorem convOpen : convert 100 true openInit.formula = some gOpen := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem checkedVF : (checkVariants theoryF 100000 100 famsF).isSome = true := by
  rw [← checkVariantsK_eq]
  decide +kernel

theorem VF_eq : checkVariants theoryF 100000 100 famsF = some VF := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp checkedVF
  simp [VF, hv]

theorem checkedOpen :
    checkS (hybridUnifier theoryF.sig) (theoryF.withRules VF) [] builtOpen.2.1 builtOpen.2.2 (.ofGFs [gOpen]) = true := by
  native_decide

-- the two facts have two unifiers modulo AC (the fresh variables stand for names, not for
-- multisets)
#guard ((hybridUnifier sig).run (Thunk.pure [⟨"x", .msg⟩, ⟨"y", .msg⟩, ⟨"a", .fresh⟩, ⟨"b", .fresh⟩])
  [(.app "union" [af, bf], .app "union" [x, y])]).map (·.length) == some 2
-- and the certificate has a step with two cases for them: with syntactic unification, which
-- gives no system for the pair, it is rejected
#guard !checkS synUnifier (theoryF.withRules VF) [] builtOpen.2.1 builtOpen.2.2 (.ofGFs [gOpen])

/-- **`open_init` holds in the semantics of the theory**, by Tamarin's proof with a case
    for each of the two unifiers modulo AC. -/
theorem open_init_holds {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]
    (hci : ConstInj PN) : Holds FN PN theoryF openInit :=
  holds_of_certS_ac_checked (sextra := []) (extra := []) rfl sigOk canonOk rulesOkF resOk lemmaOkOpen VF_eq pairOk
    groundOk hci convOpen (fun _ h => by cases h) (fun _ h => by cases h) builtOpen.2.1 builtOpen.2.2
    checkedOpen

#print axioms used_gen_holds
#print axioms used_gen_holds_computed
#print axioms used_gen_holds_trivial
#print axioms dec_gen_holds
#print axioms open_init_holds

end CertAC
