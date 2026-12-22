/-
  The algebra side of the checker on built-in equational theories, and rule variants that the
  library checks (`Cert/Algebra/Query.lean`, `Cert/Algebra/Variants.lean`).

  * The checks on a signature (`sigChecks`: certification by `tamarin-algebra`, the symbols,
    and the rewrite rules of the signature against the rules of the library's theory modulo
    the axioms, `Api.Theory.rulesAgree`) for exclusive or, Diffie-Hellman exponentiation,
    bilinear pairing and a declared AC symbol with a unit, by `decide +kernel`; with
    `sigAlgOk` they give the facts about the equational theory that the checker's proofs use
    (`EqFacts.of_sigAlg`).
  * A complete set of variants of a rule with a Diffie-Hellman exponentiation of a constant
    and of a rule with an exclusive or of two variables (seven variants), from families of
    substitutions that the library checks (`checkVariants`), by `decide +kernel` on the form
    `checkVariantsK` (`checkVariantsK_eq`). The families are written as terms by `eval_lit%`
    (`Cert/Algebra/Literal.lean`) from the library's search, which the kernel does not
    evaluate; nothing is assumed about them.
  * The same for a rule with an exponentiation of one variable by another (`ExpXY`, 48
    variants), where the kernel does not evaluate the check within 12 GB of memory: the one
    theorem here with `native_decide` (`checkedDH2`, see there).
-/
import TamarinCert.Algebra.Main
import TamarinCert.Algebra.Literal

set_option autoImplicit false

namespace CertAlgebra

open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.Algebra

def sigXor : Signature := Signature.pairing.merge Signature.exclusiveOr
def sigDH : Signature := Signature.pairing.merge Signature.diffieHellman
def sigBP : Signature := (Signature.pairing.merge Signature.diffieHellman).merge Signature.bilinearPairing
def sigUnit : Signature :=
  Signature.pairing.merge
    { funs := [⟨"f", 2, false⟩, ⟨"e", 0, false⟩], ac := [{ name := "f", unit := some "e" }] }

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

theorem algXor : sigAlgOk sigXor = true := by decide +kernel
theorem algDH : sigAlgOk sigDH = true := by decide +kernel
theorem algBP : sigAlgOk sigBP = true := by decide +kernel
theorem algUnit : sigAlgOk sigUnit = true := by decide +kernel

theorem canonXor : sigChecks sigXor 100000 = true := by decide +kernel
theorem canonDH : sigChecks sigDH 100000 = true := by decide +kernel
theorem canonBP : sigChecks sigBP 100000 = true := by decide +kernel
theorem canonUnit : sigChecks sigUnit 100000 = true := by decide +kernel

/-- The facts about the equational theory of Diffie-Hellman exponentiation: unique normal
    forms modulo the axioms, normal forms that keep the sort, instances of terms without
    reducible symbols. -/
theorem factsDH {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] [Nonempty FN] :
    EqFacts FN PN sigDH :=
  EqFacts.of_sigAlg (sigAlg_of_ok algDH) canonDH

theorem factsXor {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] [Nonempty FN] :
    EqFacts FN PN sigXor :=
  EqFacts.of_sigAlg (sigAlg_of_ok algXor) canonXor

theorem factsBP {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] [Nonempty FN] :
    EqFacts FN PN sigBP :=
  EqFacts.of_sigAlg (sigAlg_of_ok algBP) canonBP

theorem factsUnit {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] [Nonempty FN] :
    EqFacts FN PN sigUnit :=
  EqFacts.of_sigAlg (sigAlg_of_ok algUnit) canonUnit

/-! ## Variants -/

private def x : TheoryTerm := .var ⟨"x", .msg⟩
private def y : TheoryTerm := .var ⟨"y", .msg⟩
private def k : TheoryTerm := .var ⟨"k", .fresh⟩

/-- A public value raised to a fresh exponent. -/
def expRule : Rule :=
  { name := "Exp"
    premises := [⟨"Fr", false, [k]⟩]
    actions := []
    conclusions := [⟨"Out", false, [.app "exp" [.pub "g", k]]⟩] }

def theoryDH : Theory := ⟨sigDH, [expRule], [], []⟩

/-- The exclusive or of two values. -/
def xorRule : Rule :=
  { name := "Xor"
    premises := []
    actions := []
    conclusions := [⟨"Out", false, [.app "xor" [x, y]]⟩] }

def theoryXor : Theory := ⟨sigXor, [xorRule], [], []⟩

def famsDH : List (List TamarinAlgebra.Api.Subst) := eval_lit% (variantFamilies theoryDH 100).getD []
def famsXor : List (List TamarinAlgebra.Api.Subst) := eval_lit% (variantFamilies theoryXor 100).getD []

/-- The variants of `Exp`. -/
def VDH : List Rule := (checkVariants theoryDH 100000 100 famsDH).getD []
/-- The variants of `Xor`. -/
def VXor : List Rule := (checkVariants theoryXor 100000 100 famsXor).getD []

theorem checkedDH : (checkVariants theoryDH 100000 100 famsDH).isSome = true := by
  rw [← checkVariantsK_eq]
  decide +kernel
theorem checkedXor : (checkVariants theoryXor 100000 100 famsXor).isSome = true := by
  rw [← checkVariantsK_eq]
  decide +kernel

theorem VDH_eq : checkVariants theoryDH 100000 100 famsDH = some VDH := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp checkedDH
  simp [VDH, hv]
theorem VXor_eq : checkVariants theoryXor 100000 100 famsXor = some VXor := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp checkedXor
  simp [VXor, hv]

/-- `VDH` is a complete set of variants of `Exp` modulo the equations of Diffie-Hellman
    exponentiation. -/
theorem completeDH {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] (hci : ConstInj PN) :
    VariantsComplete FN PN theoryDH VDH :=
  variantsComplete_of_check (by decide +kernel) hci VDH_eq

/-- `VXor` is a complete set of variants of `Xor` modulo the equations of exclusive or. -/
theorem completeXor {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] (hci : ConstInj PN) :
    VariantsComplete FN PN theoryXor VXor :=
  variantsComplete_of_check (by decide +kernel) hci VXor_eq

/-! ## A family of 48 members

    The larger family exercises native evaluation of the variant check.
    The subsequent completeness argument uses the checked result. -/

/-- A received value raised to a received exponent. -/
def expXYRule : Rule :=
  { name := "ExpXY"
    premises := [⟨"In", false, [x]⟩, ⟨"In", false, [y]⟩]
    actions := []
    conclusions := [⟨"Out", false, [.app "exp" [x, y]]⟩] }

def theoryDH2 : Theory := ⟨sigDH, [expXYRule], [], []⟩

def famsDH2 : List (List TamarinAlgebra.Api.Subst) := eval_lit% (variantFamilies theoryDH2 100).getD []

/-- The variants of `ExpXY`. -/
def VDH2 : List Rule := (checkVariants theoryDH2 100000 100 famsDH2).getD []

theorem checkedDH2 : (checkVariants theoryDH2 100000 100 famsDH2).isSome = true := by native_decide

theorem VDH2_eq : checkVariants theoryDH2 100000 100 famsDH2 = some VDH2 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp checkedDH2
  simp [VDH2, hv]

#guard famsDH2.map (·.length) == [48]
#guard VDH2.length == 48

/-- `VDH2` is a complete set of variants of `ExpXY` modulo the equations of Diffie-Hellman
    exponentiation (with the axiom of `native_decide` for the evaluation of the check). -/
theorem completeDH2 {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] (hci : ConstInj PN) :
    VariantsComplete FN PN theoryDH2 VDH2 :=
  variantsComplete_of_check (by decide +kernel) hci VDH2_eq

#print axioms factsDH
#print axioms factsXor
#print axioms factsBP
#print axioms factsUnit
#print axioms completeDH
#print axioms completeXor
#print axioms completeDH2

end CertAlgebra
