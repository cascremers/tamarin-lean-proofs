import Distribution.examples.accountability.masters_thesis_morio.CentralizedMonitor.ReplayModel
import TamarinDyLean.ProtocolProofs.ActionArguments
import TamarinDyLean.ProtocolProofs.EquationModel
open Tamarin.Semantics
namespace CentralizedMonitor
set_option maxHeartbeats 6000000

namespace MonitorLog

inductive Shape where
  | atom
  | pair (left right : Shape)

-- Signatures expose their message to extract. The remaining operations
-- need only preserve the projection equations and distinguish pairs.
def shape : EquationModel FV PV Shape where
  fresh _ := .atom
  pub _ := .atom
  app f xs := match f.text, xs with
    | "pair", [a,b] => .pair a b
    | "fst", [.pair a _] | "snd", [.pair _ a] => a
    | "sig", [a,_] | "extract", [a] => a
    | _, _ => .atom

theorem ok : shape.Respects deep.sig.equations := by
  intro e mem σ
  repeat first
    | obtain rfl | mem := List.mem_cons.mp mem
    | exact (List.not_mem_nil mem).elim
    | rfl

abbrev M := Msg FV PV
abbrev Q := Msg.cls (FreshValue := FV) (PublicConstant := PV) deep.sig.equations
abbrev NoPair (x : M) := ¬ ∃ a : M, a.Built deep.sig ∧ ∃ b : M, b.Built deep.sig ∧
  EqE deep.sig.equations x (.app "pair" [a,b])

theorem notPair {x : M} (h : shape.eval x = .atom) : NoPair x := by
  rintro ⟨a, _, b, _, eq⟩
  have same := shape.sound ok eq
  rw [h] at same
  change Shape.atom = Shape.pair _ _ at same
  contradiction

theorem logShape {tr : Trace FV PV deep.sig.equations} (adm : deep.IsAdmissibleTrace tr)
    {x a id : M} {i : Rat}
    (seen : tr.actionOccursAt ⟨"Log", false, [Q x, Q a, Q id]⟩ i) :
    shape.eval x = .atom ∨ shape.eval x = .pair .atom .atom := by
  obtain ⟨pat, mem, σ, typed, hit⟩ := Theory.action_origin adm.1 seen
  change pat ∈ [
    ⟨"Log", false, [.var ⟨"x.3",.pub⟩, .var ⟨"a.3",.msg⟩, .var ⟨"id.1",.msg⟩]⟩,
    ⟨"Log", false, [.app "pair" [.var ⟨"x.3",.pub⟩, .var ⟨"y.2",.pub⟩],
      .var ⟨"a.4",.msg⟩, .var ⟨"id.2",.msg⟩]⟩] at mem
  obtain ⟨u, hu⟩ := typed ⟨"x.3",.pub⟩
  obtain ⟨v, hv⟩ := typed ⟨"y.2",.pub⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · have eq : Q (σ ⟨"x.3",.pub⟩) = Q x := (List.cons.inj (congrArg Fact.args hit)).1
    rw [hu] at eq
    exact .inl (shape.sound ok (Msg.cls_eq_iff.mp eq.symm))
  · have eq : Q (.app "pair" [σ ⟨"x.3",.pub⟩, σ ⟨"y.2",.pub⟩]) = Q x :=
      (List.cons.inj (congrArg Fact.args hit)).1
    rw [hu, hv] at eq
    exact .inr (shape.sound ok (Msg.cls_eq_iff.mp eq.symm))

theorem leftNotPair {tr : Trace FV PV deep.sig.equations} (adm : deep.IsAdmissibleTrace tr)
    {x y a id : M} {i : Rat}
    (seen : tr.actionOccursAt ⟨"Log", false, [Q (.app "pair" [x,y]), Q a, Q id]⟩ i) :
    NoPair x := by
  have h := logShape adm (x := .app "pair" [x,y]) seen
  change Shape.pair (shape.eval x) (shape.eval y) = _ ∨ Shape.pair (shape.eval x) (shape.eval y) = _ at h
  exact notPair (Shape.pair.inj (h.resolve_left (by intro eq; cases eq))).1

end MonitorLog
end CentralizedMonitor
