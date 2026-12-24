import External.one_for_all.output_cases_generated.Aggregate
import TamarinDyLean.ProtocolProofs.BagObservation
import TamarinDyLean.ProtocolProofs.TaggedMessage

namespace testcases.Aggregate
open Tamarin.Semantics GroundExecution BagObservation
open scoped Classical

abbrev M := Message
abbrev Q := MsgE FV PV E
abbrev pair (x y : M) : M := .app "pair" [x,y]
abbrev union (x y : M) : M := .app "union" [x,y]
abbrev agg (x : M) : M := .app "agg" [x]
abbrev pk (x : M) : M := .app "pk" [x]
abbrev sign (x y : M) : M := .app "sign" [x,y]

theorem observationOK : (model FV PV E).Respects E := by
  apply respects
  have subset : E.all (Tamarin.Semantics.Signature.pairing.rules ++ Tamarin.Semantics.Signature.signing.rules ++ acEqs "union").contains = true := by decide +kernel
  exact fun e he => List.contains_iff_mem.mp (List.all_eq_true.mp subset e he)

private noncomputable abbrev inspect := (model FV PV E).eval

theorem nodeParts {f : Tamarin.Semantics.FunctionSymbolName} {xs ys : List M}
    (free : f ∈ ["pair","sign","pk","agg"]) (same : cls (.app f xs) = cls (.app f ys)) :
    xs.map cls = ys.map cls := by
  have result := congrArg (fun q => ((model FV PV E).onClass observationOK q).2) same
  change (app f ((model FV PV E).evalList xs)).2 = (app f ((model FV PV E).evalList ys)).2 at result
  rw [EquationModel.evalList_eq_map, EquationModel.evalList_eq_map] at result
  simp only [List.mem_cons, List.not_mem_nil, or_false] at free
  rcases free with rfl | rfl | rfl | rfl <;>
    exact (by
      have h := (View.node.inj result).2
      simpa only [List.map_map, Function.comp_def, actual] using congrArg (List.map Prod.fst) h)

theorem aggPart {x y : M} (h : cls (agg x) = cls (agg y)) : cls x = cls y :=
  (List.cons.inj (nodeParts (by decide) h)).1

theorem pkPart {x y : M} (h : cls (pk x) = cls (pk y)) : cls x = cls y :=
  (List.cons.inj (nodeParts (by decide) h)).1

theorem pairParts {a b c d : M} (h : cls (pair a b) = cls (pair c d)) : cls a = cls c ∧ cls b = cls d :=
  pairClassParts (by decide +kernel) (by decide +kernel) h

theorem union_ne_pair (a b c d : M) : cls (union a b) ≠ cls (pair c d) := by
  intro h
  have view := congrArg (fun q => ((model FV PV E).onClass observationOK q).2) h
  change View.bag _ = View.node "pair" _ at view
  cases view

def pack : List M → M
  | [] => .pub "".toUTF8
  | [x] => x
  | x :: y :: xs => union x (pack (y::xs))

abbrev component (p : M × M) := pair p.1 p.2

theorem count_pack (ps : List (M × M)) (hne : ps ≠ []) (key : Q) :
    count E (pack (ps.map component)) key =
      (ps.map fun p => if cls (component p) = key then 1 else 0).sum := by
  classical
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    cases ps with
    | nil => simp [pack, component, count_pair]
    | cons q qs =>
      change count E (union (component p) (pack ((q::qs).map component))) key = _
      rw [count_union, ih (by simp)]
      simp [component, count_pair]

theorem member_of_count {ps : List (M × M)} (hne : ps ≠ []) {a b : M}
    (pos : 0 < count E (pack (ps.map component)) (cls (pair a b))) :
    ∃ p ∈ ps, cls a = cls p.1 ∧ cls b = cls p.2 := by
  classical
  apply Classical.byContradiction
  intro none
  have zero : ∀ p ∈ ps, cls (component p) ≠ cls (pair a b) := by
    intro p hp same
    have parts := pairParts same.symm
    exact none ⟨p, hp, parts⟩
  rw [count_pack ps hne] at pos
  have z : (ps.map (fun p => if cls (component p) = cls (pair a b) then 1 else 0)).sum = 0 := by
    apply List.sum_eq_zero_iff_forall_eq_nat.mpr
    intro n hn
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hn
    simp [zero p hp]
  omega

theorem selected_pair {ps : List (M × M)} (hne : ps ≠ []) {a b rest : M}
    (same : cls (union (pair a b) rest) = cls (pack (ps.map component))) :
    ∃ p ∈ ps, cls a = cls p.1 ∧ cls b = cls p.2 := by
  classical
  apply member_of_count hne
  rw [← count_congr observationOK same, count_union, count_pair]
  simp only [ite_true]
  omega

end testcases.Aggregate
