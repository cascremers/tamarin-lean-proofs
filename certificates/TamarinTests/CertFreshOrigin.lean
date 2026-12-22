import TamarinCertCore.FreshOrigin

/-! The public image of an allocated value may be tracked. A field
containing the value in clear, even under pairing, must be excluded.
A leak through an untracked field remains an explicit obligation. -/
namespace CertFreshOrigin
open Tamarin.Semantics Exposure BranchingViews Tamarin.Cert.FreshOrigin
set_option autoImplicit false

private def views (f : FunctionSymbolName) := [ArgumentView.primitive (operation f)]
private def ops : Operations [] := ⟨views, fun f _ => .primitive (operation f), by simp [views]⟩
private def a : Var := ⟨"a",.fresh⟩
private def b : Var := ⟨"b",.fresh⟩
private def pair : TheoryTerm := .app "pair" [.pub "label",.var a]
private def issue : Rule := ⟨"Issue", [Execution.freshSlot a, Execution.freshSlot b], [],
  [⟨"Record",true,[.app "pk" [.var a],pair,.var b]⟩]⟩
private def disclose : Rule := ⟨"Disclose", [⟨"Record",true,[.app "pk" [.var a], pair,.var b]⟩],
  [], [⟨"Seen",false,[.var a]⟩]⟩
private def rules := [issue,disclose,freshRule]
private def cols := columns views rules issue a

example : cols.lookup "Record" = some [0,2] := by decide
example : cols.lookup "Seen" = some [0] := by decide
example : cols.lookup "Fr" = some [] := by decide
example : (sites ops none cols (Tamarin.Cert.FreshOrigin.skip issue a) rules).map (·.1.name)
    = ["Disclose"] := by decide

#print axioms Tamarin.Cert.FreshOrigin.origin
#print axioms Tamarin.Cert.FreshOrigin.issued_record
#print axioms Tamarin.Cert.FreshOrigin.fresh_match

end CertFreshOrigin
