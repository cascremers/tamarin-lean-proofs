import TamarinCertCore.AutoSources

set_option autoImplicit false

open Tamarin.Semantics Tamarin.Cert

namespace TamarinTests.CertAutoSources

private def x : TheoryTerm := .var ⟨"x", .msg⟩
private def y : TheoryTerm := .var ⟨"y", .msg⟩
private def z : TheoryTerm := .var ⟨"z", .msg⟩
private def t : TheoryTerm := .app "h" [x]
private def b : Tamarin.Semantics.Fact TheoryTerm := ⟨"Seen", false, [y]⟩
private def a : Tamarin.Semantics.Fact TheoryTerm := ⟨"Extra", false, [x, y, t]⟩
private def v : Tamarin.Semantics.Rule := ⟨"R", [⟨"P", false, [t]⟩], [b,b], [⟨"Out", false, [y]⟩]⟩
private def w : Tamarin.Semantics.Rule := { v with actions := a :: v.actions }
private def p : Formula := .not (.ex (.time ⟨"i"⟩) (.action b ⟨"i"⟩))
private def q : Formula := .all (.time ⟨"j"⟩) (.not (.action a ⟨"j"⟩))
private def T : Theory := ⟨{}, [v], [p], []⟩

example : autoSourcesOk T [v] [v] p = true := by native_decide
example : autoSourcesOk T [v] [w] p = true := by native_decide
example : autoSourcesOk T [v] [{ w with actions := [b,a,b,a] }] p = true := by native_decide
example : autoSourcesOk T [v] [w] q = false := by native_decide
example : autoSourcesOk { T with restrictions := [q] } [v] [w] p = false := by native_decide
example : autoSourcesOk T [v] [{ v with actions := [a] }] p = false := by native_decide
example : autoSourcesOk T [v] [{ w with actions := {a with name := "Seen"} :: v.actions }] p = false := by native_decide
example : autoSourcesOk T [v] [{ w with actions := {a with args := [z]} :: v.actions }] p = false := by native_decide
example : autoSourcesOk T [v] [{ w with actions := {a with args := [.app "h" [y]]} :: v.actions }] p = false := by native_decide
example : autoSourcesOk T [v] [{ w with premises := [] }] p = false := by native_decide
example : autoSourcesOk T [v] [{ w with conclusions := [] }] p = false := by native_decide
example : autoSourcesOk T [v] [{ w with name := "other" }] p = false := by native_decide
example : autoSourcesOk T [v] [w,w] p = false := by native_decide
example : autoSourcesOk T [v] [] p = false := by native_decide

example {FN PN : Type} [PubConst PN] (h : NoCounterexampleMod FN PN (T.withRules [w]) p) :
    NoCounterexampleMod FN PN (T.withRules [v]) p :=
  noCounterexample_of_autoSources (T := T) (V := [v]) (W := [w]) (by native_decide) h

example {FN PN : Type} [PubConst PN] (h : NoCounterexampleMod FN PN (T.withRules [w]) p .dh) :
    NoCounterexampleMod FN PN (T.withRules [v]) p .dh :=
  noCounterexample_of_autoSources (T := T) (V := [v]) (W := [w]) (by native_decide) h

#print axioms noCounterexample_of_autoSources

end TamarinTests.CertAutoSources
