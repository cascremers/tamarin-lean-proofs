import TamarinCertCore.SignatureOrigin

/-! A signature is forwarded alongside a value extracted from an opaque
hash. Only the signature column can be tracked through both rules. -/
namespace CertSignatureOrigin
open Tamarin.Semantics Exposure BranchingViews Tamarin.Cert.SignatureOrigin
set_option autoImplicit false

private def views (f : FunctionSymbolName) := [ArgumentView.primitive (operation f)]
private def ops : Operations [] := ⟨views, fun f _ => .primitive (operation f), by simp [views]⟩

private def x : TheoryTerm := .var ⟨"x", .msg⟩
private def signed : TheoryTerm := .app "sign" [.pub "data", .pub "key"]
private def rules : List Rule :=
  [⟨"HashInput", [], [], [⟨"Hash", false, [.app "h" [.pub "data"]]⟩]⟩,
   ⟨"Emit", [⟨"Hash", false, [.app "h" [x]]⟩], [], [⟨"Pair", false, [x, signed]⟩]⟩,
   ⟨"Relay", [⟨"Pair", false, [x, .var ⟨"s", .msg⟩]⟩], [],
     [⟨"Result", false, [.var ⟨"s", .msg⟩, x]⟩]⟩]

private def cols := infer views rules
private def sources (cs : Columns) :=
  sites ops (some "sign") cs Tamarin.Cert.SignatureOrigin.skip rules

example : closed (sources (Tamarin.Cert.FieldOrigin.allColumns rules)) = false := by decide
example : cols.lookup "Hash" = some [0] := by decide
example : cols.lookup "Pair" = some [1] := by decide
example : cols.lookup "Result" = some [0] := by decide
example : closed (sources cols) = true := by decide
example : (sources cols).map (·.1.name) = ["Emit"] := by decide

private def payload (first second : TheoryTerm) : TheoryTerm :=
  .app "pair" [first, .app "pair" [second, x]]

example : compatible (payload x (.pub "a")) (payload (.pub "b") (.pub "a")) := by decide
example : compatible (payload x (.pub "a")) (payload x (.pub "b")) = false := by decide

-- The second component is nested under two pairs. A field from
-- the first component cannot be transported to that position.
example : projects (payload x (.pub "a")) (payload (.pub "b") x) (.pub "a") x := by decide
example : projects (payload x (.pub "a")) (payload (.pub "b") x) (.pub "a") (.pub "b") = false := by decide

#print axioms Tamarin.Cert.SignatureOrigin.project_eq
#print axioms Tamarin.Cert.SignatureOrigin.origin
#print axioms Tamarin.Cert.SignatureOrigin.compatible_of_eq

end CertSignatureOrigin
