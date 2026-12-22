/-
  A complete set of variants of the rules of a theory, checked by `tamarin-algebra`
  (`Cert/Algebra/Variants.lean`), for a theory whose rules apply reducible function symbols to
  variables: `Dec` decrypts a received message with a key, `Proj` projects a received message.

  The main path (`complete`, `variantsComplete_of_check`): the families of substitutions are
  those of the library's search (`variantFamilies`), written as a term by `eval_lit%`
  (`Cert/Algebra/Literal.lean`; the kernel does not evaluate the search, and nothing is
  assumed about the families); `checkVariants` on them is evaluated by the kernel
  (`decide +kernel`) in its form `checkVariantsK` (`checkVariantsK_eq`).

  The computing path (`complete_computed`, `variantsComplete_of_compute`): `computeVariants`
  runs the library's search; its evaluation (`computed`, which includes `sigChecks`) is by
  the tactic `cbv`, whose proof the kernel checks without further axioms; the fragment
  (`sigCert`) by `decide +kernel`. Both paths give the same rules (`same`).
-/
import TamarinCert.Algebra.Variants
import TamarinCert.Algebra.Literal

set_option autoImplicit false

namespace CertVariants

open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.Algebra

def sig : Signature := Signature.pairing.merge Signature.symmetricEncryption

private def c : TheoryTerm := .var ⟨"c", .msg⟩
private def k : TheoryTerm := .var ⟨"k", .fresh⟩
private def p : TheoryTerm := .var ⟨"p", .msg⟩

def decRule : Rule :=
  { name := "Dec"
    premises := [⟨"In", false, [c]⟩, ⟨"Key", true, [k]⟩]
    actions := [⟨"Got", false, [.app "sdec" [c, k]]⟩]
    conclusions := [⟨"Out", false, [.app "sdec" [c, k]]⟩] }

def projRule : Rule :=
  { name := "Proj"
    premises := [⟨"In", false, [p]⟩]
    actions := []
    conclusions := [⟨"Out", false, [.app "fst" [p]]⟩, ⟨"St", false, [.app "snd" [p], .pub "tag"]⟩] }

def theory : Theory := ⟨sig, [decRule, projRule], [], []⟩

/-- The families of substitutions of the two rules, from the library's search. -/
def fams : List (List TamarinAlgebra.Api.Subst) := eval_lit% (variantFamilies theory 100).getD []

/-- The variants of the two rules, from the families that the library checks. -/
def V : List Rule := (checkVariants theory 100 100 fams).getD []

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 40000000 in
theorem checked : (checkVariants theory 100 100 fams).isSome = true := by
  rw [← checkVariantsK_eq]
  decide +kernel

theorem V_eq : checkVariants theory 100 100 fams = some V := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp checked
  simp [V, hv]

/-- `V` is a complete set of variants of the rules of `theory`: the two rules as written,
    `Dec` with `c` an encryption under `k`, and `Proj` with `p` a pair. -/
theorem complete {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN] (hci : ConstInj PN) :
    VariantsComplete FN PN theory V :=
  variantsComplete_of_check (by decide +kernel) hci V_eq

#guard V.map (·.name) == ["Dec", "Dec", "Proj", "Proj"]

/-! ## The computing path -/

/-- The variants of the two rules, computed by `tamarin-algebra`. -/
def VC : List Rule := (computeVariants theory 100 100).getD []

set_option maxRecDepth 100000 in
set_option cbv.maxSteps 5000000 in
set_option maxHeartbeats 4000000 in
theorem computed : (computeVariants theory 100 100).isSome = true := by cbv

theorem VC_eq : computeVariants theory 100 100 = some VC := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp computed
  simp [VC, hv]

theorem sigCert : SigCert sig := sigCert_of_ok (by decide +kernel)

/-- `VC` is a complete set of variants of the rules of `theory`, by the library's statement
    about its search. -/
theorem complete_computed {FN PN : Type} [PubConst PN] [DecidableEq FN] [DecidableEq PN]
    (hci : ConstInj PN) : VariantsComplete FN PN theory VC :=
  variantsComplete_of_compute sigCert.nat hci VC_eq

-- the two paths give the same rules
#guard reprStr V == reprStr VC

#print axioms complete
#print axioms complete_computed

end CertVariants
