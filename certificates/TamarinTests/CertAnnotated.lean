import TamarinCertCore.Annotated

set_option autoImplicit false

open Tamarin.Semantics Tamarin.Cert Tamarin.Cert.NormalForm

namespace TamarinTests.CertAnnotated

private def i : TimepointVar := ⟨"i"⟩
private def j : TimepointVar := ⟨"j"⟩
private def m : TheoryTerm := .var ⟨"m", .msg⟩
private def know : Formula := .action (kuAct m) i
private def seen : Formula := .action ⟨"Seen", false, [m]⟩ j
private def witness (p : Formula) := Formula.ex (.time i) (.ex (.time j) p)

-- Conjunct order and a local binder that shadows i in a different conjunct.
example : witnessPattern (witness (.and know seen)) = true := by decide
example : witnessPattern (witness (.and seen know)) = true := by decide
example : witnessPattern (witness (.and know (.all (.time i) (.tless i j)))) = true := by decide

-- Moving the knowledge action must preserve every other condition.
example : witnessPattern (witness (.and know (.tless i j))) = false := by decide
example : witnessPattern (witness (.and know (.teq j i))) = false := by decide
example : witnessPattern (witness (.and know (.action (kuAct m) j))) = false := by decide
example : witnessPattern (witness (.and know (.not know))) = false := by decide
example : witnessPattern (witness (.or know seen)) = false := by decide
example : witnessPattern (.ex (.time j) know) = false := by decide
example : witnessPattern (.all (.time i) know) = false := by decide
example : witnessPattern (witness (.action ⟨"KU", true, [m]⟩ i)) = false := by decide

#print axioms TraceCoverage.witness

end TamarinTests.CertAnnotated
